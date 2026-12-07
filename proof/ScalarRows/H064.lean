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
/-- Fully split scalar CSR row 140046, above 459377. -/
theorem row_140046 : ordinaryPi (FullData.A.row (140046 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 459377) := ⟨Elkies28.K28Q052.datum108.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140046 : Fin 149155) 459377
    Elkies28.K28Q052.datum108.translatedRoot Elkies28.K28Q052.datum109.translatedRoot Elkies28.K28Q052.datum110.translatedRoot
    Elkies28.K28Q052.datum108.exponent Elkies28.K28Q052.datum109.exponent Elkies28.K28Q052.datum110.exponent
    Elkies28.K28Q052.datum108.root Elkies28.K28Q052.datum109.root Elkies28.K28Q052.datum110.root
    38325 38326 38327
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum108 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum108 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum108 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38325, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum109 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum109 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum109 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38326, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum110 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum110 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum110 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38327, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140046) =
      [(38325, 2), (38326, 2), (38327, 2)])

/-- Fully split scalar CSR row 140047, above 459383. -/
theorem row_140047 : ordinaryPi (FullData.A.row (140047 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 459383) := ⟨Elkies28.K28Q052.datum111.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140047 : Fin 149155) 459383
    Elkies28.K28Q052.datum111.translatedRoot Elkies28.K28Q052.datum112.translatedRoot Elkies28.K28Q052.datum113.translatedRoot
    Elkies28.K28Q052.datum111.exponent Elkies28.K28Q052.datum112.exponent Elkies28.K28Q052.datum113.exponent
    Elkies28.K28Q052.datum111.root Elkies28.K28Q052.datum112.root Elkies28.K28Q052.datum113.root
    38328 38329 38330
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum111 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum111 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum111 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38328, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum112 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum112 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum112 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38329, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum113 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum113 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum113 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38330, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140047) =
      [(38328, 2), (38329, 2), (38330, 2)])

/-- Fully split scalar CSR row 140048, above 459427. -/
theorem row_140048 : ordinaryPi (FullData.A.row (140048 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 459427) := ⟨Elkies28.K28Q052.datum115.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140048 : Fin 149155) 459427
    Elkies28.K28Q052.datum115.translatedRoot Elkies28.K28Q052.datum116.translatedRoot Elkies28.K28Q052.datum117.translatedRoot
    Elkies28.K28Q052.datum115.exponent Elkies28.K28Q052.datum116.exponent Elkies28.K28Q052.datum117.exponent
    Elkies28.K28Q052.datum115.root Elkies28.K28Q052.datum116.root Elkies28.K28Q052.datum117.root
    38332 38333 38334
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum115 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum115 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum115 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38332, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum116 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum116 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum116 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38333, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum117 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum117 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum117 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38334, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140048) =
      [(38332, 2), (38333, 2), (38334, 2)])

/-- Fully split scalar CSR row 140049, above 459463. -/
theorem row_140049 : ordinaryPi (FullData.A.row (140049 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 459463) := ⟨Elkies28.K28Q052.datum119.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140049 : Fin 149155) 459463
    Elkies28.K28Q052.datum119.translatedRoot Elkies28.K28Q052.datum120.translatedRoot Elkies28.K28Q052.datum121.translatedRoot
    Elkies28.K28Q052.datum119.exponent Elkies28.K28Q052.datum120.exponent Elkies28.K28Q052.datum121.exponent
    Elkies28.K28Q052.datum119.root Elkies28.K28Q052.datum120.root Elkies28.K28Q052.datum121.root
    38336 38337 38338
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum119 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum119 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum119 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38336, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum120 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum120 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum120 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38337, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum121 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum121 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum121 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38338, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140049) =
      [(38336, 2), (38337, 2), (38338, 2)])

/-- Fully split scalar CSR row 140050, above 459469. -/
theorem row_140050 : ordinaryPi (FullData.A.row (140050 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 459469) := ⟨Elkies28.K28Q052.datum123.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140050 : Fin 149155) 459469
    Elkies28.K28Q052.datum123.translatedRoot Elkies28.K28Q052.datum124.translatedRoot Elkies28.K28Q052.datum125.translatedRoot
    Elkies28.K28Q052.datum123.exponent Elkies28.K28Q052.datum124.exponent Elkies28.K28Q052.datum125.exponent
    Elkies28.K28Q052.datum123.root Elkies28.K28Q052.datum124.root Elkies28.K28Q052.datum125.root
    38340 38341 38342
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum123 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum123 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum123 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38340, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum124 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum124 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum124 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38341, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum125 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum125 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum125 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38342, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140050) =
      [(38340, 2), (38341, 2), (38342, 2)])

/-- Fully split scalar CSR row 140051, above 459479. -/
theorem row_140051 : ordinaryPi (FullData.A.row (140051 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 459479) := ⟨Elkies28.K28Q052.datum126.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140051 : Fin 149155) 459479
    Elkies28.K28Q052.datum126.translatedRoot Elkies28.K28Q052.datum127.translatedRoot Elkies28.K28Q052.datum128.translatedRoot
    Elkies28.K28Q052.datum126.exponent Elkies28.K28Q052.datum127.exponent Elkies28.K28Q052.datum128.exponent
    Elkies28.K28Q052.datum126.root Elkies28.K28Q052.datum127.root Elkies28.K28Q052.datum128.root
    38343 38344 38345
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum126 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum126 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum126 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38343, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum127 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum127 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum127 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38344, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum128 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum128 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum128 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38345, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140051) =
      [(38343, 2), (38344, 2), (38345, 2)])

/-- Fully split scalar CSR row 140052, above 459611. -/
theorem row_140052 : ordinaryPi (FullData.A.row (140052 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 459611) := ⟨Elkies28.K28Q052.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140052 : Fin 149155) 459611
    Elkies28.K28Q052.datum134.translatedRoot Elkies28.K28Q052.datum135.translatedRoot Elkies28.K28Q052.datum136.translatedRoot
    Elkies28.K28Q052.datum134.exponent Elkies28.K28Q052.datum135.exponent Elkies28.K28Q052.datum136.exponent
    Elkies28.K28Q052.datum134.root Elkies28.K28Q052.datum135.root Elkies28.K28Q052.datum136.root
    38351 38352 38353
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum134 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum134 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum134 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38351, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum135 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum135 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum135 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38352, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum136 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum136 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum136 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38353, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140052) =
      [(38351, 2), (38352, 2), (38353, 2)])

/-- Fully split scalar CSR row 140053, above 459649. -/
theorem row_140053 : ordinaryPi (FullData.A.row (140053 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 459649) := ⟨Elkies28.K28Q052.datum140.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140053 : Fin 149155) 459649
    Elkies28.K28Q052.datum140.translatedRoot Elkies28.K28Q052.datum141.translatedRoot Elkies28.K28Q052.datum142.translatedRoot
    Elkies28.K28Q052.datum140.exponent Elkies28.K28Q052.datum141.exponent Elkies28.K28Q052.datum142.exponent
    Elkies28.K28Q052.datum140.root Elkies28.K28Q052.datum141.root Elkies28.K28Q052.datum142.root
    38357 38358 38359
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum140 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum140 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum140 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38357, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum141 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum141 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum141 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38358, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum142 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum142 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum142 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38359, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140053) =
      [(38357, 2), (38358, 2), (38359, 2)])

/-- Fully split scalar CSR row 140054, above 459817. -/
theorem row_140054 : ordinaryPi (FullData.A.row (140054 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 459817) := ⟨Elkies28.K28Q052.datum148.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140054 : Fin 149155) 459817
    Elkies28.K28Q052.datum148.translatedRoot Elkies28.K28Q052.datum149.translatedRoot Elkies28.K28Q052.datum150.translatedRoot
    Elkies28.K28Q052.datum148.exponent Elkies28.K28Q052.datum149.exponent Elkies28.K28Q052.datum150.exponent
    Elkies28.K28Q052.datum148.root Elkies28.K28Q052.datum149.root Elkies28.K28Q052.datum150.root
    38365 38366 38367
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum148 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum148 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum148 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38365, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum149 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum149 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum149 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38366, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum150 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum150 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum150 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38367, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140054) =
      [(38365, 2), (38366, 2), (38367, 2)])

/-- Fully split scalar CSR row 140055, above 460051. -/
theorem row_140055 : ordinaryPi (FullData.A.row (140055 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 460051) := ⟨Elkies28.K28Q052.datum157.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140055 : Fin 149155) 460051
    Elkies28.K28Q052.datum157.translatedRoot Elkies28.K28Q052.datum158.translatedRoot Elkies28.K28Q052.datum159.translatedRoot
    Elkies28.K28Q052.datum157.exponent Elkies28.K28Q052.datum158.exponent Elkies28.K28Q052.datum159.exponent
    Elkies28.K28Q052.datum157.root Elkies28.K28Q052.datum158.root Elkies28.K28Q052.datum159.root
    38374 38375 38376
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum157 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum157 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum157 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38374, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum158 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum158 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum158 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38375, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum159 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum159 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum159 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38376, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140055) =
      [(38374, 2), (38375, 2), (38376, 2)])

/-- Fully split scalar CSR row 140056, above 460063. -/
theorem row_140056 : ordinaryPi (FullData.A.row (140056 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 460063) := ⟨Elkies28.K28Q052.datum160.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140056 : Fin 149155) 460063
    Elkies28.K28Q052.datum160.translatedRoot Elkies28.K28Q052.datum161.translatedRoot Elkies28.K28Q052.datum162.translatedRoot
    Elkies28.K28Q052.datum160.exponent Elkies28.K28Q052.datum161.exponent Elkies28.K28Q052.datum162.exponent
    Elkies28.K28Q052.datum160.root Elkies28.K28Q052.datum161.root Elkies28.K28Q052.datum162.root
    38377 38378 38379
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum160 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum160 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum160 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38377, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum161 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum161 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum161 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38378, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum162 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum162 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum162 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38379, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140056) =
      [(38377, 2), (38378, 2), (38379, 2)])

/-- Fully split scalar CSR row 140057, above 460079. -/
theorem row_140057 : ordinaryPi (FullData.A.row (140057 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 460079) := ⟨Elkies28.K28Q052.datum163.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140057 : Fin 149155) 460079
    Elkies28.K28Q052.datum163.translatedRoot Elkies28.K28Q052.datum164.translatedRoot Elkies28.K28Q052.datum165.translatedRoot
    Elkies28.K28Q052.datum163.exponent Elkies28.K28Q052.datum164.exponent Elkies28.K28Q052.datum165.exponent
    Elkies28.K28Q052.datum163.root Elkies28.K28Q052.datum164.root Elkies28.K28Q052.datum165.root
    38380 38381 38382
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum163 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum163 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum163 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38380, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum164 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum164 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum164 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38381, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum165 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum165 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum165 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38382, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140057) =
      [(38380, 2), (38381, 2), (38382, 2)])

/-- Fully split scalar CSR row 140058, above 460087. -/
theorem row_140058 : ordinaryPi (FullData.A.row (140058 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 460087) := ⟨Elkies28.K28Q052.datum166.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140058 : Fin 149155) 460087
    Elkies28.K28Q052.datum166.translatedRoot Elkies28.K28Q052.datum167.translatedRoot Elkies28.K28Q052.datum168.translatedRoot
    Elkies28.K28Q052.datum166.exponent Elkies28.K28Q052.datum167.exponent Elkies28.K28Q052.datum168.exponent
    Elkies28.K28Q052.datum166.root Elkies28.K28Q052.datum167.root Elkies28.K28Q052.datum168.root
    38383 38384 38385
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum166 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum166 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum166 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38383, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum167 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum167 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum167 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38384, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum168 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum168 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum168 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38385, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140058) =
      [(38383, 2), (38384, 2), (38385, 2)])

/-- Fully split scalar CSR row 140059, above 460289. -/
theorem row_140059 : ordinaryPi (FullData.A.row (140059 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 460289) := ⟨Elkies28.K28Q052.datum178.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140059 : Fin 149155) 460289
    Elkies28.K28Q052.datum178.translatedRoot Elkies28.K28Q052.datum179.translatedRoot Elkies28.K28Q052.datum180.translatedRoot
    Elkies28.K28Q052.datum178.exponent Elkies28.K28Q052.datum179.exponent Elkies28.K28Q052.datum180.exponent
    Elkies28.K28Q052.datum178.root Elkies28.K28Q052.datum179.root Elkies28.K28Q052.datum180.root
    38395 38396 38397
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum178 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum178 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum178 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38395, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum179 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum179 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum179 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38396, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum180 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum180 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum180 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38397, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140059) =
      [(38395, 2), (38396, 2), (38397, 2)])

/-- Fully split scalar CSR row 140060, above 460403. -/
theorem row_140060 : ordinaryPi (FullData.A.row (140060 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 460403) := ⟨Elkies28.K28Q052.datum184.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140060 : Fin 149155) 460403
    Elkies28.K28Q052.datum184.translatedRoot Elkies28.K28Q052.datum185.translatedRoot Elkies28.K28Q052.datum186.translatedRoot
    Elkies28.K28Q052.datum184.exponent Elkies28.K28Q052.datum185.exponent Elkies28.K28Q052.datum186.exponent
    Elkies28.K28Q052.datum184.root Elkies28.K28Q052.datum185.root Elkies28.K28Q052.datum186.root
    38401 38402 38403
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum184 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum184 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum184 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38401, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum185 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum185 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum185 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38402, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum186 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum186 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum186 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38403, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140060) =
      [(38401, 2), (38402, 2), (38403, 2)])

/-- Fully split scalar CSR row 140061, above 460409. -/
theorem row_140061 : ordinaryPi (FullData.A.row (140061 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 460409) := ⟨Elkies28.K28Q052.datum187.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140061 : Fin 149155) 460409
    Elkies28.K28Q052.datum187.translatedRoot Elkies28.K28Q052.datum188.translatedRoot Elkies28.K28Q052.datum189.translatedRoot
    Elkies28.K28Q052.datum187.exponent Elkies28.K28Q052.datum188.exponent Elkies28.K28Q052.datum189.exponent
    Elkies28.K28Q052.datum187.root Elkies28.K28Q052.datum188.root Elkies28.K28Q052.datum189.root
    38404 38405 38406
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum187 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum187 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum187 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38404, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum188 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum188 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum188 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38405, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum189 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum189 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum189 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38406, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140061) =
      [(38404, 2), (38405, 2), (38406, 2)])

/-- Fully split scalar CSR row 140062, above 460477. -/
theorem row_140062 : ordinaryPi (FullData.A.row (140062 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 460477) := ⟨Elkies28.K28Q052.datum191.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140062 : Fin 149155) 460477
    Elkies28.K28Q052.datum191.translatedRoot Elkies28.K28Q052.datum192.translatedRoot Elkies28.K28Q052.datum193.translatedRoot
    Elkies28.K28Q052.datum191.exponent Elkies28.K28Q052.datum192.exponent Elkies28.K28Q052.datum193.exponent
    Elkies28.K28Q052.datum191.root Elkies28.K28Q052.datum192.root Elkies28.K28Q052.datum193.root
    38408 38409 38410
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum191 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum191 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum191 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38408, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum192 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum192 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum192 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38409, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum193 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum193 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum193 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38410, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140062) =
      [(38408, 2), (38409, 2), (38410, 2)])

/-- Fully split scalar CSR row 140063, above 460543. -/
theorem row_140063 : ordinaryPi (FullData.A.row (140063 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 460543) := ⟨Elkies28.K28Q052.datum194.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140063 : Fin 149155) 460543
    Elkies28.K28Q052.datum194.translatedRoot Elkies28.K28Q052.datum195.translatedRoot Elkies28.K28Q052.datum196.translatedRoot
    Elkies28.K28Q052.datum194.exponent Elkies28.K28Q052.datum195.exponent Elkies28.K28Q052.datum196.exponent
    Elkies28.K28Q052.datum194.root Elkies28.K28Q052.datum195.root Elkies28.K28Q052.datum196.root
    38411 38412 38413
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum194 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum194 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum194 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38411, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum195 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum195 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum195 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38412, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum196 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum196 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum196 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38413, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140063) =
      [(38411, 2), (38412, 2), (38413, 2)])

/-- Fully split scalar CSR row 140064, above 460619. -/
theorem row_140064 : ordinaryPi (FullData.A.row (140064 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 460619) := ⟨Elkies28.K28Q052.datum198.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140064 : Fin 149155) 460619
    Elkies28.K28Q052.datum198.translatedRoot Elkies28.K28Q052.datum199.translatedRoot Elkies28.K28Q052.datum200.translatedRoot
    Elkies28.K28Q052.datum198.exponent Elkies28.K28Q052.datum199.exponent Elkies28.K28Q052.datum200.exponent
    Elkies28.K28Q052.datum198.root Elkies28.K28Q052.datum199.root Elkies28.K28Q052.datum200.root
    38415 38416 38417
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum198 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum198 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum198 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38415, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum199 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum199 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum199 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38416, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum200 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum200 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum200 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38417, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140064) =
      [(38415, 2), (38416, 2), (38417, 2)])

/-- Fully split scalar CSR row 140065, above 460633. -/
theorem row_140065 : ordinaryPi (FullData.A.row (140065 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 460633) := ⟨Elkies28.K28Q052.datum202.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140065 : Fin 149155) 460633
    Elkies28.K28Q052.datum202.translatedRoot Elkies28.K28Q052.datum203.translatedRoot Elkies28.K28Q052.datum204.translatedRoot
    Elkies28.K28Q052.datum202.exponent Elkies28.K28Q052.datum203.exponent Elkies28.K28Q052.datum204.exponent
    Elkies28.K28Q052.datum202.root Elkies28.K28Q052.datum203.root Elkies28.K28Q052.datum204.root
    38419 38420 38421
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum202 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum202 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum202 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38419, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum203 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum203 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum203 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38420, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum204 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum204 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum204 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38421, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140065) =
      [(38419, 2), (38420, 2), (38421, 2)])

/-- Fully split scalar CSR row 140066, above 460637. -/
theorem row_140066 : ordinaryPi (FullData.A.row (140066 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 460637) := ⟨Elkies28.K28Q052.datum205.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140066 : Fin 149155) 460637
    Elkies28.K28Q052.datum205.translatedRoot Elkies28.K28Q052.datum206.translatedRoot Elkies28.K28Q052.datum207.translatedRoot
    Elkies28.K28Q052.datum205.exponent Elkies28.K28Q052.datum206.exponent Elkies28.K28Q052.datum207.exponent
    Elkies28.K28Q052.datum205.root Elkies28.K28Q052.datum206.root Elkies28.K28Q052.datum207.root
    38422 38423 38424
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum205 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum205 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum205 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38422, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum206 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum206 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum206 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38423, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum207 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum207 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum207 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38424, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140066) =
      [(38422, 2), (38423, 2), (38424, 2)])

/-- Fully split scalar CSR row 140067, above 460657. -/
theorem row_140067 : ordinaryPi (FullData.A.row (140067 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 460657) := ⟨Elkies28.K28Q052.datum208.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140067 : Fin 149155) 460657
    Elkies28.K28Q052.datum208.translatedRoot Elkies28.K28Q052.datum209.translatedRoot Elkies28.K28Q052.datum210.translatedRoot
    Elkies28.K28Q052.datum208.exponent Elkies28.K28Q052.datum209.exponent Elkies28.K28Q052.datum210.exponent
    Elkies28.K28Q052.datum208.root Elkies28.K28Q052.datum209.root Elkies28.K28Q052.datum210.root
    38425 38426 38427
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum208 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum208 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum208 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38425, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum209 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum209 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum209 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38426, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum210 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum210 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum210 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38427, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140067) =
      [(38425, 2), (38426, 2), (38427, 2)])

/-- Fully split scalar CSR row 140068, above 460709. -/
theorem row_140068 : ordinaryPi (FullData.A.row (140068 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 460709) := ⟨Elkies28.K28Q052.datum212.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140068 : Fin 149155) 460709
    Elkies28.K28Q052.datum212.translatedRoot Elkies28.K28Q052.datum213.translatedRoot Elkies28.K28Q052.datum214.translatedRoot
    Elkies28.K28Q052.datum212.exponent Elkies28.K28Q052.datum213.exponent Elkies28.K28Q052.datum214.exponent
    Elkies28.K28Q052.datum212.root Elkies28.K28Q052.datum213.root Elkies28.K28Q052.datum214.root
    38429 38430 38431
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum212 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum212 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum212 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38429, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum213 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum213 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum213 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38430, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum214 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum214 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum214 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38431, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140068) =
      [(38429, 2), (38430, 2), (38431, 2)])

/-- Fully split scalar CSR row 140069, above 460787. -/
theorem row_140069 : ordinaryPi (FullData.A.row (140069 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 460787) := ⟨Elkies28.K28Q052.datum219.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140069 : Fin 149155) 460787
    Elkies28.K28Q052.datum219.translatedRoot Elkies28.K28Q052.datum220.translatedRoot Elkies28.K28Q052.datum221.translatedRoot
    Elkies28.K28Q052.datum219.exponent Elkies28.K28Q052.datum220.exponent Elkies28.K28Q052.datum221.exponent
    Elkies28.K28Q052.datum219.root Elkies28.K28Q052.datum220.root Elkies28.K28Q052.datum221.root
    38436 38437 38438
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum219 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum219 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum219 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38436, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum220 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum220 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum220 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38437, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum221 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum221 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum221 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38438, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140069) =
      [(38436, 2), (38437, 2), (38438, 2)])

/-- Fully split scalar CSR row 140070, above 460987. -/
theorem row_140070 : ordinaryPi (FullData.A.row (140070 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 460987) := ⟨Elkies28.K28Q052.datum232.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140070 : Fin 149155) 460987
    Elkies28.K28Q052.datum232.translatedRoot Elkies28.K28Q052.datum233.translatedRoot Elkies28.K28Q052.datum234.translatedRoot
    Elkies28.K28Q052.datum232.exponent Elkies28.K28Q052.datum233.exponent Elkies28.K28Q052.datum234.exponent
    Elkies28.K28Q052.datum232.root Elkies28.K28Q052.datum233.root Elkies28.K28Q052.datum234.root
    38449 38450 38451
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum232 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum232 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum232 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38449, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum233 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum233 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum233 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38450, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum234 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum234 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum234 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38451, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140070) =
      [(38449, 2), (38450, 2), (38451, 2)])

/-- Fully split scalar CSR row 140071, above 461009. -/
theorem row_140071 : ordinaryPi (FullData.A.row (140071 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 461009) := ⟨Elkies28.K28Q052.datum236.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140071 : Fin 149155) 461009
    Elkies28.K28Q052.datum236.translatedRoot Elkies28.K28Q052.datum237.translatedRoot Elkies28.K28Q052.datum238.translatedRoot
    Elkies28.K28Q052.datum236.exponent Elkies28.K28Q052.datum237.exponent Elkies28.K28Q052.datum238.exponent
    Elkies28.K28Q052.datum236.root Elkies28.K28Q052.datum237.root Elkies28.K28Q052.datum238.root
    38453 38454 38455
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum236 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum236 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum236 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38453, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum237 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum237 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum237 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38454, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum238 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum238 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum238 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38455, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140071) =
      [(38453, 2), (38454, 2), (38455, 2)])

/-- Fully split scalar CSR row 140072, above 461053. -/
theorem row_140072 : ordinaryPi (FullData.A.row (140072 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 461053) := ⟨Elkies28.K28Q052.datum242.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140072 : Fin 149155) 461053
    Elkies28.K28Q052.datum242.translatedRoot Elkies28.K28Q052.datum243.translatedRoot Elkies28.K28Q052.datum244.translatedRoot
    Elkies28.K28Q052.datum242.exponent Elkies28.K28Q052.datum243.exponent Elkies28.K28Q052.datum244.exponent
    Elkies28.K28Q052.datum242.root Elkies28.K28Q052.datum243.root Elkies28.K28Q052.datum244.root
    38459 38460 38461
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum242 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum242 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum242 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38459, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum243 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum243 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum243 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38460, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum244 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum244 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum244 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38461, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140072) =
      [(38459, 2), (38460, 2), (38461, 2)])

/-- Fully split scalar CSR row 140073, above 461233. -/
theorem row_140073 : ordinaryPi (FullData.A.row (140073 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 461233) := ⟨Elkies28.K28Q052.datum249.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140073 : Fin 149155) 461233
    Elkies28.K28Q052.datum249.translatedRoot Elkies28.K28Q052.datum250.translatedRoot Elkies28.K28Q052.datum251.translatedRoot
    Elkies28.K28Q052.datum249.exponent Elkies28.K28Q052.datum250.exponent Elkies28.K28Q052.datum251.exponent
    Elkies28.K28Q052.datum249.root Elkies28.K28Q052.datum250.root Elkies28.K28Q052.datum251.root
    38466 38467 38468
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum249 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum249 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum249 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38466, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum250 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum250 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum250 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38467, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum251 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum251 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum251 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38468, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140073) =
      [(38466, 2), (38467, 2), (38468, 2)])

/-- Fully split scalar CSR row 140074, above 461269. -/
theorem row_140074 : ordinaryPi (FullData.A.row (140074 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 461269) := ⟨Elkies28.K28Q052.datum253.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140074 : Fin 149155) 461269
    Elkies28.K28Q052.datum253.translatedRoot Elkies28.K28Q052.datum254.translatedRoot Elkies28.K28Q052.datum255.translatedRoot
    Elkies28.K28Q052.datum253.exponent Elkies28.K28Q052.datum254.exponent Elkies28.K28Q052.datum255.exponent
    Elkies28.K28Q052.datum253.root Elkies28.K28Q052.datum254.root Elkies28.K28Q052.datum255.root
    38470 38471 38472
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum253 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum253 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum253 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38470, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum254 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum254 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum254 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38471, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum255 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum255 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum255 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38472, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140074) =
      [(38470, 2), (38471, 2), (38472, 2)])

/-- Fully split scalar CSR row 140075, above 461273. -/
theorem row_140075 : ordinaryPi (FullData.A.row (140075 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 461273) := ⟨Elkies28.K28Q052.datum256.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140075 : Fin 149155) 461273
    Elkies28.K28Q052.datum256.translatedRoot Elkies28.K28Q052.datum257.translatedRoot Elkies28.K28Q052.datum258.translatedRoot
    Elkies28.K28Q052.datum256.exponent Elkies28.K28Q052.datum257.exponent Elkies28.K28Q052.datum258.exponent
    Elkies28.K28Q052.datum256.root Elkies28.K28Q052.datum257.root Elkies28.K28Q052.datum258.root
    38473 38474 38475
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum256 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum256 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum256 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38473, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum257 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum257 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum257 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38474, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum258 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum258 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum258 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38475, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140075) =
      [(38473, 2), (38474, 2), (38475, 2)])

/-- Fully split scalar CSR row 140076, above 461413. -/
theorem row_140076 : ordinaryPi (FullData.A.row (140076 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 461413) := ⟨Elkies28.K28Q052.datum268.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140076 : Fin 149155) 461413
    Elkies28.K28Q052.datum268.translatedRoot Elkies28.K28Q052.datum269.translatedRoot Elkies28.K28Q052.datum270.translatedRoot
    Elkies28.K28Q052.datum268.exponent Elkies28.K28Q052.datum269.exponent Elkies28.K28Q052.datum270.exponent
    Elkies28.K28Q052.datum268.root Elkies28.K28Q052.datum269.root Elkies28.K28Q052.datum270.root
    38485 38486 38487
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum268 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum268 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum268 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38485, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum269 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum269 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum269 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38486, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum270 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum270 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum270 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38487, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140076) =
      [(38485, 2), (38486, 2), (38487, 2)])

/-- Fully split scalar CSR row 140077, above 461441. -/
theorem row_140077 : ordinaryPi (FullData.A.row (140077 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 461441) := ⟨Elkies28.K28Q052.datum272.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140077 : Fin 149155) 461441
    Elkies28.K28Q052.datum272.translatedRoot Elkies28.K28Q052.datum273.translatedRoot Elkies28.K28Q052.datum274.translatedRoot
    Elkies28.K28Q052.datum272.exponent Elkies28.K28Q052.datum273.exponent Elkies28.K28Q052.datum274.exponent
    Elkies28.K28Q052.datum272.root Elkies28.K28Q052.datum273.root Elkies28.K28Q052.datum274.root
    38489 38490 38491
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum272 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum272 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum272 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38489, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum273 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum273 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum273 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38490, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum274 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum274 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum274 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38491, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140077) =
      [(38489, 2), (38490, 2), (38491, 2)])

/-- Fully split scalar CSR row 140078, above 461443. -/
theorem row_140078 : ordinaryPi (FullData.A.row (140078 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 461443) := ⟨Elkies28.K28Q052.datum275.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140078 : Fin 149155) 461443
    Elkies28.K28Q052.datum275.translatedRoot Elkies28.K28Q052.datum276.translatedRoot Elkies28.K28Q052.datum277.translatedRoot
    Elkies28.K28Q052.datum275.exponent Elkies28.K28Q052.datum276.exponent Elkies28.K28Q052.datum277.exponent
    Elkies28.K28Q052.datum275.root Elkies28.K28Q052.datum276.root Elkies28.K28Q052.datum277.root
    38492 38493 38494
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum275 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum275 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum275 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38492, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum276 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum276 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum276 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38493, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum277 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum277 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum277 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38494, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140078) =
      [(38492, 2), (38493, 2), (38494, 2)])

/-- Fully split scalar CSR row 140079, above 461521. -/
theorem row_140079 : ordinaryPi (FullData.A.row (140079 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 461521) := ⟨Elkies28.K28Q052.datum279.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140079 : Fin 149155) 461521
    Elkies28.K28Q052.datum279.translatedRoot Elkies28.K28Q052.datum280.translatedRoot Elkies28.K28Q052.datum281.translatedRoot
    Elkies28.K28Q052.datum279.exponent Elkies28.K28Q052.datum280.exponent Elkies28.K28Q052.datum281.exponent
    Elkies28.K28Q052.datum279.root Elkies28.K28Q052.datum280.root Elkies28.K28Q052.datum281.root
    38496 38497 38498
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum279 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum279 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum279 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38496, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum280 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum280 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum280 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38497, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum281 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum281 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum281 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38498, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140079) =
      [(38496, 2), (38497, 2), (38498, 2)])

/-- Fully split scalar CSR row 140080, above 461609. -/
theorem row_140080 : ordinaryPi (FullData.A.row (140080 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 461609) := ⟨Elkies28.K28Q052.datum284.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140080 : Fin 149155) 461609
    Elkies28.K28Q052.datum284.translatedRoot Elkies28.K28Q052.datum285.translatedRoot Elkies28.K28Q052.datum286.translatedRoot
    Elkies28.K28Q052.datum284.exponent Elkies28.K28Q052.datum285.exponent Elkies28.K28Q052.datum286.exponent
    Elkies28.K28Q052.datum284.root Elkies28.K28Q052.datum285.root Elkies28.K28Q052.datum286.root
    38501 38502 38503
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum284 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum284 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum284 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38501, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum285 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum285 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum285 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38502, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum286 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum286 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum286 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38503, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140080) =
      [(38501, 2), (38502, 2), (38503, 2)])

/-- Fully split scalar CSR row 140081, above 461653. -/
theorem row_140081 : ordinaryPi (FullData.A.row (140081 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 461653) := ⟨Elkies28.K28Q052.datum288.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140081 : Fin 149155) 461653
    Elkies28.K28Q052.datum288.translatedRoot Elkies28.K28Q052.datum289.translatedRoot Elkies28.K28Q052.datum290.translatedRoot
    Elkies28.K28Q052.datum288.exponent Elkies28.K28Q052.datum289.exponent Elkies28.K28Q052.datum290.exponent
    Elkies28.K28Q052.datum288.root Elkies28.K28Q052.datum289.root Elkies28.K28Q052.datum290.root
    38505 38506 38507
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum288 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum288 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum288 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38505, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum289 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum289 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum289 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38506, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum290 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum290 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum290 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38507, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140081) =
      [(38505, 2), (38506, 2), (38507, 2)])

/-- Fully split scalar CSR row 140082, above 461687. -/
theorem row_140082 : ordinaryPi (FullData.A.row (140082 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 461687) := ⟨Elkies28.K28Q052.datum291.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140082 : Fin 149155) 461687
    Elkies28.K28Q052.datum291.translatedRoot Elkies28.K28Q052.datum292.translatedRoot Elkies28.K28Q052.datum293.translatedRoot
    Elkies28.K28Q052.datum291.exponent Elkies28.K28Q052.datum292.exponent Elkies28.K28Q052.datum293.exponent
    Elkies28.K28Q052.datum291.root Elkies28.K28Q052.datum292.root Elkies28.K28Q052.datum293.root
    38508 38509 38510
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum291 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum291 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum291 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38508, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum292 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum292 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum292 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38509, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum293 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum293 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum293 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38510, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140082) =
      [(38508, 2), (38509, 2), (38510, 2)])

/-- Fully split scalar CSR row 140083, above 461803. -/
theorem row_140083 : ordinaryPi (FullData.A.row (140083 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 461803) := ⟨Elkies28.K28Q052.datum298.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140083 : Fin 149155) 461803
    Elkies28.K28Q052.datum298.translatedRoot Elkies28.K28Q052.datum299.translatedRoot Elkies28.K28Q052.datum300.translatedRoot
    Elkies28.K28Q052.datum298.exponent Elkies28.K28Q052.datum299.exponent Elkies28.K28Q052.datum300.exponent
    Elkies28.K28Q052.datum298.root Elkies28.K28Q052.datum299.root Elkies28.K28Q052.datum300.root
    38515 38516 38517
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum298 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum298 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum298 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38515, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum299 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum299 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum299 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38516, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum300 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum300 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum300 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38517, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140083) =
      [(38515, 2), (38516, 2), (38517, 2)])

/-- Fully split scalar CSR row 140084, above 461957. -/
theorem row_140084 : ordinaryPi (FullData.A.row (140084 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 461957) := ⟨Elkies28.K28Q052.datum307.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140084 : Fin 149155) 461957
    Elkies28.K28Q052.datum307.translatedRoot Elkies28.K28Q052.datum308.translatedRoot Elkies28.K28Q052.datum309.translatedRoot
    Elkies28.K28Q052.datum307.exponent Elkies28.K28Q052.datum308.exponent Elkies28.K28Q052.datum309.exponent
    Elkies28.K28Q052.datum307.root Elkies28.K28Q052.datum308.root Elkies28.K28Q052.datum309.root
    38524 38525 38526
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum307 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum307 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum307 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38524, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum308 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum308 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum308 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38525, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum309 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum309 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum309 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38526, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140084) =
      [(38524, 2), (38525, 2), (38526, 2)])

/-- Fully split scalar CSR row 140085, above 461977. -/
theorem row_140085 : ordinaryPi (FullData.A.row (140085 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 461977) := ⟨Elkies28.K28Q052.datum310.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140085 : Fin 149155) 461977
    Elkies28.K28Q052.datum310.translatedRoot Elkies28.K28Q052.datum311.translatedRoot Elkies28.K28Q052.datum312.translatedRoot
    Elkies28.K28Q052.datum310.exponent Elkies28.K28Q052.datum311.exponent Elkies28.K28Q052.datum312.exponent
    Elkies28.K28Q052.datum310.root Elkies28.K28Q052.datum311.root Elkies28.K28Q052.datum312.root
    38527 38528 38529
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum310 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum310 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum310 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38527, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum311 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum311 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum311 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38528, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum312 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum312 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum312 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38529, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140085) =
      [(38527, 2), (38528, 2), (38529, 2)])

/-- Fully split scalar CSR row 140086, above 462079. -/
theorem row_140086 : ordinaryPi (FullData.A.row (140086 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 462079) := ⟨Elkies28.K28Q052.datum316.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140086 : Fin 149155) 462079
    Elkies28.K28Q052.datum316.translatedRoot Elkies28.K28Q052.datum317.translatedRoot Elkies28.K28Q052.datum318.translatedRoot
    Elkies28.K28Q052.datum316.exponent Elkies28.K28Q052.datum317.exponent Elkies28.K28Q052.datum318.exponent
    Elkies28.K28Q052.datum316.root Elkies28.K28Q052.datum317.root Elkies28.K28Q052.datum318.root
    38533 38534 38535
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum316 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum316 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum316 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38533, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum317 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum317 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum317 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38534, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum318 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum318 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum318 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38535, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140086) =
      [(38533, 2), (38534, 2), (38535, 2)])

/-- Fully split scalar CSR row 140087, above 462103. -/
theorem row_140087 : ordinaryPi (FullData.A.row (140087 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 462103) := ⟨Elkies28.K28Q052.datum319.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140087 : Fin 149155) 462103
    Elkies28.K28Q052.datum319.translatedRoot Elkies28.K28Q052.datum320.translatedRoot Elkies28.K28Q052.datum321.translatedRoot
    Elkies28.K28Q052.datum319.exponent Elkies28.K28Q052.datum320.exponent Elkies28.K28Q052.datum321.exponent
    Elkies28.K28Q052.datum319.root Elkies28.K28Q052.datum320.root Elkies28.K28Q052.datum321.root
    38536 38537 38538
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum319 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum319 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum319 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38536, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum320 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum320 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum320 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38537, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum321 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum321 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum321 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38538, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140087) =
      [(38536, 2), (38537, 2), (38538, 2)])

/-- Fully split scalar CSR row 140088, above 462109. -/
theorem row_140088 : ordinaryPi (FullData.A.row (140088 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 462109) := ⟨Elkies28.K28Q052.datum322.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140088 : Fin 149155) 462109
    Elkies28.K28Q052.datum322.translatedRoot Elkies28.K28Q052.datum323.translatedRoot Elkies28.K28Q052.datum324.translatedRoot
    Elkies28.K28Q052.datum322.exponent Elkies28.K28Q052.datum323.exponent Elkies28.K28Q052.datum324.exponent
    Elkies28.K28Q052.datum322.root Elkies28.K28Q052.datum323.root Elkies28.K28Q052.datum324.root
    38539 38540 38541
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum322 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum322 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum322 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38539, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum323 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum323 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum323 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38540, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum324 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum324 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum324 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38541, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140088) =
      [(38539, 2), (38540, 2), (38541, 2)])

/-- Fully split scalar CSR row 140089, above 462373. -/
theorem row_140089 : ordinaryPi (FullData.A.row (140089 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 462373) := ⟨Elkies28.K28Q052.datum331.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140089 : Fin 149155) 462373
    Elkies28.K28Q052.datum331.translatedRoot Elkies28.K28Q052.datum332.translatedRoot Elkies28.K28Q052.datum333.translatedRoot
    Elkies28.K28Q052.datum331.exponent Elkies28.K28Q052.datum332.exponent Elkies28.K28Q052.datum333.exponent
    Elkies28.K28Q052.datum331.root Elkies28.K28Q052.datum332.root Elkies28.K28Q052.datum333.root
    38548 38549 38550
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum331 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum331 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum331 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38548, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum332 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum332 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum332 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38549, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum333 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum333 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum333 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38550, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140089) =
      [(38548, 2), (38549, 2), (38550, 2)])

/-- Fully split scalar CSR row 140090, above 462409. -/
theorem row_140090 : ordinaryPi (FullData.A.row (140090 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 462409) := ⟨Elkies28.K28Q052.datum334.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140090 : Fin 149155) 462409
    Elkies28.K28Q052.datum334.translatedRoot Elkies28.K28Q052.datum335.translatedRoot Elkies28.K28Q052.datum336.translatedRoot
    Elkies28.K28Q052.datum334.exponent Elkies28.K28Q052.datum335.exponent Elkies28.K28Q052.datum336.exponent
    Elkies28.K28Q052.datum334.root Elkies28.K28Q052.datum335.root Elkies28.K28Q052.datum336.root
    38551 38552 38553
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum334 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum334 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum334 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38551, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum335 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum335 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum335 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38552, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum336 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum336 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum336 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38553, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140090) =
      [(38551, 2), (38552, 2), (38553, 2)])

/-- Fully split scalar CSR row 140091, above 462467. -/
theorem row_140091 : ordinaryPi (FullData.A.row (140091 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 462467) := ⟨Elkies28.K28Q052.datum340.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140091 : Fin 149155) 462467
    Elkies28.K28Q052.datum340.translatedRoot Elkies28.K28Q052.datum341.translatedRoot Elkies28.K28Q052.datum342.translatedRoot
    Elkies28.K28Q052.datum340.exponent Elkies28.K28Q052.datum341.exponent Elkies28.K28Q052.datum342.exponent
    Elkies28.K28Q052.datum340.root Elkies28.K28Q052.datum341.root Elkies28.K28Q052.datum342.root
    38557 38558 38559
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum340 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum340 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum340 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38557, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum341 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum341 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum341 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38558, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum342 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum342 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum342 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38559, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140091) =
      [(38557, 2), (38558, 2), (38559, 2)])

/-- Fully split scalar CSR row 140092, above 462491. -/
theorem row_140092 : ordinaryPi (FullData.A.row (140092 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 462491) := ⟨Elkies28.K28Q052.datum344.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140092 : Fin 149155) 462491
    Elkies28.K28Q052.datum344.translatedRoot Elkies28.K28Q052.datum345.translatedRoot Elkies28.K28Q052.datum346.translatedRoot
    Elkies28.K28Q052.datum344.exponent Elkies28.K28Q052.datum345.exponent Elkies28.K28Q052.datum346.exponent
    Elkies28.K28Q052.datum344.root Elkies28.K28Q052.datum345.root Elkies28.K28Q052.datum346.root
    38561 38562 38563
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum344 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum344 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum344 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38561, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum345 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum345 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum345 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38562, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum346 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum346 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum346 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38563, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140092) =
      [(38561, 2), (38562, 2), (38563, 2)])

/-- Fully split scalar CSR row 140093, above 462643. -/
theorem row_140093 : ordinaryPi (FullData.A.row (140093 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 462643) := ⟨Elkies28.K28Q052.datum353.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140093 : Fin 149155) 462643
    Elkies28.K28Q052.datum353.translatedRoot Elkies28.K28Q052.datum354.translatedRoot Elkies28.K28Q052.datum355.translatedRoot
    Elkies28.K28Q052.datum353.exponent Elkies28.K28Q052.datum354.exponent Elkies28.K28Q052.datum355.exponent
    Elkies28.K28Q052.datum353.root Elkies28.K28Q052.datum354.root Elkies28.K28Q052.datum355.root
    38570 38571 38572
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum353 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum353 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum353 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38570, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum354 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum354 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum354 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38571, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum355 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum355 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum355 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38572, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140093) =
      [(38570, 2), (38571, 2), (38572, 2)])

/-- Fully split scalar CSR row 140094, above 462733. -/
theorem row_140094 : ordinaryPi (FullData.A.row (140094 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 462733) := ⟨Elkies28.K28Q052.datum361.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140094 : Fin 149155) 462733
    Elkies28.K28Q052.datum361.translatedRoot Elkies28.K28Q052.datum362.translatedRoot Elkies28.K28Q052.datum363.translatedRoot
    Elkies28.K28Q052.datum361.exponent Elkies28.K28Q052.datum362.exponent Elkies28.K28Q052.datum363.exponent
    Elkies28.K28Q052.datum361.root Elkies28.K28Q052.datum362.root Elkies28.K28Q052.datum363.root
    38578 38579 38580
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum361 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum361 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum361 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38578, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum362 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum362 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum362 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38579, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum363 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum363 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum363 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38580, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140094) =
      [(38578, 2), (38579, 2), (38580, 2)])

/-- Fully split scalar CSR row 140095, above 462773. -/
theorem row_140095 : ordinaryPi (FullData.A.row (140095 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 462773) := ⟨Elkies28.K28Q052.datum365.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140095 : Fin 149155) 462773
    Elkies28.K28Q052.datum365.translatedRoot Elkies28.K28Q052.datum366.translatedRoot Elkies28.K28Q052.datum367.translatedRoot
    Elkies28.K28Q052.datum365.exponent Elkies28.K28Q052.datum366.exponent Elkies28.K28Q052.datum367.exponent
    Elkies28.K28Q052.datum365.root Elkies28.K28Q052.datum366.root Elkies28.K28Q052.datum367.root
    38582 38583 38584
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum365 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum365 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum365 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38582, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum366 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum366 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum366 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38583, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum367 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum367 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum367 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38584, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140095) =
      [(38582, 2), (38583, 2), (38584, 2)])

/-- Fully split scalar CSR row 140096, above 463093. -/
theorem row_140096 : ordinaryPi (FullData.A.row (140096 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 463093) := ⟨Elkies28.K28Q052.datum378.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140096 : Fin 149155) 463093
    Elkies28.K28Q052.datum378.translatedRoot Elkies28.K28Q052.datum379.translatedRoot Elkies28.K28Q052.datum380.translatedRoot
    Elkies28.K28Q052.datum378.exponent Elkies28.K28Q052.datum379.exponent Elkies28.K28Q052.datum380.exponent
    Elkies28.K28Q052.datum378.root Elkies28.K28Q052.datum379.root Elkies28.K28Q052.datum380.root
    38595 38596 38597
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum378 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum378 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum378 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38595, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum379 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum379 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum379 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38596, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum380 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum380 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum380 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38597, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140096) =
      [(38595, 2), (38596, 2), (38597, 2)])

/-- Fully split scalar CSR row 140097, above 463103. -/
theorem row_140097 : ordinaryPi (FullData.A.row (140097 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 463103) := ⟨Elkies28.K28Q052.datum381.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140097 : Fin 149155) 463103
    Elkies28.K28Q052.datum381.translatedRoot Elkies28.K28Q052.datum382.translatedRoot Elkies28.K28Q052.datum383.translatedRoot
    Elkies28.K28Q052.datum381.exponent Elkies28.K28Q052.datum382.exponent Elkies28.K28Q052.datum383.exponent
    Elkies28.K28Q052.datum381.root Elkies28.K28Q052.datum382.root Elkies28.K28Q052.datum383.root
    38598 38599 38600
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum381 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum381 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum381 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38598, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum382 ∈ Elkies28.K28C192.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum382 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum382 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38599, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum383 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum383 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum383 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38600, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140097) =
      [(38598, 2), (38599, 2), (38600, 2)])

/-- Fully split scalar CSR row 140098, above 463313. -/
theorem row_140098 : ordinaryPi (FullData.A.row (140098 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 463313) := ⟨Elkies28.K28Q052.datum395.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140098 : Fin 149155) 463313
    Elkies28.K28Q052.datum395.translatedRoot Elkies28.K28Q052.datum396.translatedRoot Elkies28.K28Q052.datum397.translatedRoot
    Elkies28.K28Q052.datum395.exponent Elkies28.K28Q052.datum396.exponent Elkies28.K28Q052.datum397.exponent
    Elkies28.K28Q052.datum395.root Elkies28.K28Q052.datum396.root Elkies28.K28Q052.datum397.root
    38612 38613 38614
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum395 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum395 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum395 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38612, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum396 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum396 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum396 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38613, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum397 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum397 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum397 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38614, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140098) =
      [(38612, 2), (38613, 2), (38614, 2)])

/-- Fully split scalar CSR row 140099, above 463343. -/
theorem row_140099 : ordinaryPi (FullData.A.row (140099 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 463343) := ⟨Elkies28.K28Q052.datum399.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140099 : Fin 149155) 463343
    Elkies28.K28Q052.datum399.translatedRoot Elkies28.K28Q053.datum000.translatedRoot Elkies28.K28Q053.datum001.translatedRoot
    Elkies28.K28Q052.datum399.exponent Elkies28.K28Q053.datum000.exponent Elkies28.K28Q053.datum001.exponent
    Elkies28.K28Q052.datum399.root Elkies28.K28Q053.datum000.root Elkies28.K28Q053.datum001.root
    38616 38617 38618
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum399 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum399 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum399 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38616, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum000 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum000 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum000 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38617, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum001 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum001 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum001 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38618, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140099) =
      [(38616, 2), (38617, 2), (38618, 2)])

/-- Fully split scalar CSR row 140100, above 463433. -/
theorem row_140100 : ordinaryPi (FullData.A.row (140100 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 463433) := ⟨Elkies28.K28Q053.datum003.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140100 : Fin 149155) 463433
    Elkies28.K28Q053.datum003.translatedRoot Elkies28.K28Q053.datum004.translatedRoot Elkies28.K28Q053.datum005.translatedRoot
    Elkies28.K28Q053.datum003.exponent Elkies28.K28Q053.datum004.exponent Elkies28.K28Q053.datum005.exponent
    Elkies28.K28Q053.datum003.root Elkies28.K28Q053.datum004.root Elkies28.K28Q053.datum005.root
    38620 38621 38622
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum003 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum003 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum003 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38620, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum004 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum004 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum004 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38621, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum005 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum005 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum005 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38622, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140100) =
      [(38620, 2), (38621, 2), (38622, 2)])

/-- Fully split scalar CSR row 140101, above 463459. -/
theorem row_140101 : ordinaryPi (FullData.A.row (140101 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 463459) := ⟨Elkies28.K28Q053.datum010.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140101 : Fin 149155) 463459
    Elkies28.K28Q053.datum010.translatedRoot Elkies28.K28Q053.datum011.translatedRoot Elkies28.K28Q053.datum012.translatedRoot
    Elkies28.K28Q053.datum010.exponent Elkies28.K28Q053.datum011.exponent Elkies28.K28Q053.datum012.exponent
    Elkies28.K28Q053.datum010.root Elkies28.K28Q053.datum011.root Elkies28.K28Q053.datum012.root
    38627 38628 38629
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum010 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum010 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum010 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38627, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum011 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum011 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum011 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38628, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum012 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum012 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum012 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38629, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140101) =
      [(38627, 2), (38628, 2), (38629, 2)])

/-- Fully split scalar CSR row 140102, above 463549. -/
theorem row_140102 : ordinaryPi (FullData.A.row (140102 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 463549) := ⟨Elkies28.K28Q053.datum018.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140102 : Fin 149155) 463549
    Elkies28.K28Q053.datum018.translatedRoot Elkies28.K28Q053.datum019.translatedRoot Elkies28.K28Q053.datum020.translatedRoot
    Elkies28.K28Q053.datum018.exponent Elkies28.K28Q053.datum019.exponent Elkies28.K28Q053.datum020.exponent
    Elkies28.K28Q053.datum018.root Elkies28.K28Q053.datum019.root Elkies28.K28Q053.datum020.root
    38635 38636 38637
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum018 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum018 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum018 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38635, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum019 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum019 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum019 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38636, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum020 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum020 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum020 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38637, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140102) =
      [(38635, 2), (38636, 2), (38637, 2)])

/-- Fully split scalar CSR row 140103, above 463613. -/
theorem row_140103 : ordinaryPi (FullData.A.row (140103 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 463613) := ⟨Elkies28.K28Q053.datum021.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140103 : Fin 149155) 463613
    Elkies28.K28Q053.datum021.translatedRoot Elkies28.K28Q053.datum022.translatedRoot Elkies28.K28Q053.datum023.translatedRoot
    Elkies28.K28Q053.datum021.exponent Elkies28.K28Q053.datum022.exponent Elkies28.K28Q053.datum023.exponent
    Elkies28.K28Q053.datum021.root Elkies28.K28Q053.datum022.root Elkies28.K28Q053.datum023.root
    38638 38639 38640
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum021 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum021 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum021 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38638, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum022 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum022 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum022 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38639, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum023 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum023 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum023 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38640, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140103) =
      [(38638, 2), (38639, 2), (38640, 2)])

/-- Fully split scalar CSR row 140104, above 463633. -/
theorem row_140104 : ordinaryPi (FullData.A.row (140104 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 463633) := ⟨Elkies28.K28Q053.datum025.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140104 : Fin 149155) 463633
    Elkies28.K28Q053.datum025.translatedRoot Elkies28.K28Q053.datum026.translatedRoot Elkies28.K28Q053.datum027.translatedRoot
    Elkies28.K28Q053.datum025.exponent Elkies28.K28Q053.datum026.exponent Elkies28.K28Q053.datum027.exponent
    Elkies28.K28Q053.datum025.root Elkies28.K28Q053.datum026.root Elkies28.K28Q053.datum027.root
    38642 38643 38644
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum025 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum025 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum025 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38642, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum026 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum026 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum026 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38643, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum027 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum027 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum027 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38644, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140104) =
      [(38642, 2), (38643, 2), (38644, 2)])

/-- Fully split scalar CSR row 140105, above 463753. -/
theorem row_140105 : ordinaryPi (FullData.A.row (140105 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 463753) := ⟨Elkies28.K28Q053.datum033.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140105 : Fin 149155) 463753
    Elkies28.K28Q053.datum033.translatedRoot Elkies28.K28Q053.datum034.translatedRoot Elkies28.K28Q053.datum035.translatedRoot
    Elkies28.K28Q053.datum033.exponent Elkies28.K28Q053.datum034.exponent Elkies28.K28Q053.datum035.exponent
    Elkies28.K28Q053.datum033.root Elkies28.K28Q053.datum034.root Elkies28.K28Q053.datum035.root
    38650 38651 38652
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum033 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum033 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum033 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38650, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum034 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum034 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum034 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38651, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum035 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum035 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum035 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38652, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140105) =
      [(38650, 2), (38651, 2), (38652, 2)])

/-- Fully split scalar CSR row 140106, above 463849. -/
theorem row_140106 : ordinaryPi (FullData.A.row (140106 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 463849) := ⟨Elkies28.K28Q053.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140106 : Fin 149155) 463849
    Elkies28.K28Q053.datum041.translatedRoot Elkies28.K28Q053.datum042.translatedRoot Elkies28.K28Q053.datum043.translatedRoot
    Elkies28.K28Q053.datum041.exponent Elkies28.K28Q053.datum042.exponent Elkies28.K28Q053.datum043.exponent
    Elkies28.K28Q053.datum041.root Elkies28.K28Q053.datum042.root Elkies28.K28Q053.datum043.root
    38658 38659 38660
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum041 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum041 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum041 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38658, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum042 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum042 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum042 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38659, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum043 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum043 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum043 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38660, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140106) =
      [(38658, 2), (38659, 2), (38660, 2)])

/-- Fully split scalar CSR row 140107, above 463963. -/
theorem row_140107 : ordinaryPi (FullData.A.row (140107 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 463963) := ⟨Elkies28.K28Q053.datum052.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140107 : Fin 149155) 463963
    Elkies28.K28Q053.datum052.translatedRoot Elkies28.K28Q053.datum053.translatedRoot Elkies28.K28Q053.datum054.translatedRoot
    Elkies28.K28Q053.datum052.exponent Elkies28.K28Q053.datum053.exponent Elkies28.K28Q053.datum054.exponent
    Elkies28.K28Q053.datum052.root Elkies28.K28Q053.datum053.root Elkies28.K28Q053.datum054.root
    38669 38670 38671
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum052 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum052 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum052 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38669, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum053 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum053 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum053 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38670, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum054 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum054 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum054 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38671, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140107) =
      [(38669, 2), (38670, 2), (38671, 2)])

/-- Fully split scalar CSR row 140108, above 464011. -/
theorem row_140108 : ordinaryPi (FullData.A.row (140108 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 464011) := ⟨Elkies28.K28Q053.datum057.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140108 : Fin 149155) 464011
    Elkies28.K28Q053.datum057.translatedRoot Elkies28.K28Q053.datum058.translatedRoot Elkies28.K28Q053.datum059.translatedRoot
    Elkies28.K28Q053.datum057.exponent Elkies28.K28Q053.datum058.exponent Elkies28.K28Q053.datum059.exponent
    Elkies28.K28Q053.datum057.root Elkies28.K28Q053.datum058.root Elkies28.K28Q053.datum059.root
    38674 38675 38676
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum057 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum057 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum057 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38674, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum058 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum058 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum058 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38675, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum059 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum059 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum059 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38676, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140108) =
      [(38674, 2), (38675, 2), (38676, 2)])

/-- Fully split scalar CSR row 140109, above 464131. -/
theorem row_140109 : ordinaryPi (FullData.A.row (140109 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 464131) := ⟨Elkies28.K28Q053.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140109 : Fin 149155) 464131
    Elkies28.K28Q053.datum067.translatedRoot Elkies28.K28Q053.datum068.translatedRoot Elkies28.K28Q053.datum069.translatedRoot
    Elkies28.K28Q053.datum067.exponent Elkies28.K28Q053.datum068.exponent Elkies28.K28Q053.datum069.exponent
    Elkies28.K28Q053.datum067.root Elkies28.K28Q053.datum068.root Elkies28.K28Q053.datum069.root
    38684 38685 38686
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum067 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum067 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum067 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38684, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum068 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum068 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum068 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38685, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum069 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum069 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum069 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38686, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140109) =
      [(38684, 2), (38685, 2), (38686, 2)])

/-- Fully split scalar CSR row 140110, above 464141. -/
theorem row_140110 : ordinaryPi (FullData.A.row (140110 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 464141) := ⟨Elkies28.K28Q053.datum071.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140110 : Fin 149155) 464141
    Elkies28.K28Q053.datum071.translatedRoot Elkies28.K28Q053.datum072.translatedRoot Elkies28.K28Q053.datum073.translatedRoot
    Elkies28.K28Q053.datum071.exponent Elkies28.K28Q053.datum072.exponent Elkies28.K28Q053.datum073.exponent
    Elkies28.K28Q053.datum071.root Elkies28.K28Q053.datum072.root Elkies28.K28Q053.datum073.root
    38688 38689 38690
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum071 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum071 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum071 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38688, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum072 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum072 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum072 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38689, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum073 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum073 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum073 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38690, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140110) =
      [(38688, 2), (38689, 2), (38690, 2)])

/-- Fully split scalar CSR row 140111, above 464257. -/
theorem row_140111 : ordinaryPi (FullData.A.row (140111 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 464257) := ⟨Elkies28.K28Q053.datum080.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140111 : Fin 149155) 464257
    Elkies28.K28Q053.datum080.translatedRoot Elkies28.K28Q053.datum081.translatedRoot Elkies28.K28Q053.datum082.translatedRoot
    Elkies28.K28Q053.datum080.exponent Elkies28.K28Q053.datum081.exponent Elkies28.K28Q053.datum082.exponent
    Elkies28.K28Q053.datum080.root Elkies28.K28Q053.datum081.root Elkies28.K28Q053.datum082.root
    38697 38698 38699
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum080 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum080 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum080 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38697, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum081 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum081 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum081 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38698, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum082 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum082 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum082 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38699, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140111) =
      [(38697, 2), (38698, 2), (38699, 2)])

/-- Fully split scalar CSR row 140112, above 464291. -/
theorem row_140112 : ordinaryPi (FullData.A.row (140112 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 464291) := ⟨Elkies28.K28Q053.datum086.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140112 : Fin 149155) 464291
    Elkies28.K28Q053.datum086.translatedRoot Elkies28.K28Q053.datum087.translatedRoot Elkies28.K28Q053.datum088.translatedRoot
    Elkies28.K28Q053.datum086.exponent Elkies28.K28Q053.datum087.exponent Elkies28.K28Q053.datum088.exponent
    Elkies28.K28Q053.datum086.root Elkies28.K28Q053.datum087.root Elkies28.K28Q053.datum088.root
    38703 38704 38705
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum086 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum086 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum086 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38703, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum087 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum087 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum087 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38704, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum088 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum088 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum088 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38705, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140112) =
      [(38703, 2), (38704, 2), (38705, 2)])

/-- Fully split scalar CSR row 140113, above 464327. -/
theorem row_140113 : ordinaryPi (FullData.A.row (140113 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 464327) := ⟨Elkies28.K28Q053.datum091.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140113 : Fin 149155) 464327
    Elkies28.K28Q053.datum091.translatedRoot Elkies28.K28Q053.datum092.translatedRoot Elkies28.K28Q053.datum093.translatedRoot
    Elkies28.K28Q053.datum091.exponent Elkies28.K28Q053.datum092.exponent Elkies28.K28Q053.datum093.exponent
    Elkies28.K28Q053.datum091.root Elkies28.K28Q053.datum092.root Elkies28.K28Q053.datum093.root
    38708 38709 38710
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum091 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum091 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum091 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38708, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum092 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum092 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum092 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38709, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum093 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum093 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum093 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38710, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140113) =
      [(38708, 2), (38709, 2), (38710, 2)])

/-- Fully split scalar CSR row 140114, above 464459. -/
theorem row_140114 : ordinaryPi (FullData.A.row (140114 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 464459) := ⟨Elkies28.K28Q053.datum098.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140114 : Fin 149155) 464459
    Elkies28.K28Q053.datum098.translatedRoot Elkies28.K28Q053.datum099.translatedRoot Elkies28.K28Q053.datum100.translatedRoot
    Elkies28.K28Q053.datum098.exponent Elkies28.K28Q053.datum099.exponent Elkies28.K28Q053.datum100.exponent
    Elkies28.K28Q053.datum098.root Elkies28.K28Q053.datum099.root Elkies28.K28Q053.datum100.root
    38715 38716 38717
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum098 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum098 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum098 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38715, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum099 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum099 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum099 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum100 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum100 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum100 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38717, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140114) =
      [(38715, 2), (38716, 2), (38717, 2)])

/-- Fully split scalar CSR row 140115, above 464467. -/
theorem row_140115 : ordinaryPi (FullData.A.row (140115 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 464467) := ⟨Elkies28.K28Q053.datum101.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140115 : Fin 149155) 464467
    Elkies28.K28Q053.datum101.translatedRoot Elkies28.K28Q053.datum102.translatedRoot Elkies28.K28Q053.datum103.translatedRoot
    Elkies28.K28Q053.datum101.exponent Elkies28.K28Q053.datum102.exponent Elkies28.K28Q053.datum103.exponent
    Elkies28.K28Q053.datum101.root Elkies28.K28Q053.datum102.root Elkies28.K28Q053.datum103.root
    38718 38719 38720
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum101 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum101 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum101 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38718, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum102 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum102 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum102 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38719, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum103 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum103 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum103 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38720, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140115) =
      [(38718, 2), (38719, 2), (38720, 2)])

/-- Fully split scalar CSR row 140116, above 464483. -/
theorem row_140116 : ordinaryPi (FullData.A.row (140116 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 464483) := ⟨Elkies28.K28Q053.datum105.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140116 : Fin 149155) 464483
    Elkies28.K28Q053.datum105.translatedRoot Elkies28.K28Q053.datum106.translatedRoot Elkies28.K28Q053.datum107.translatedRoot
    Elkies28.K28Q053.datum105.exponent Elkies28.K28Q053.datum106.exponent Elkies28.K28Q053.datum107.exponent
    Elkies28.K28Q053.datum105.root Elkies28.K28Q053.datum106.root Elkies28.K28Q053.datum107.root
    38722 38723 38724
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum105 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum105 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum105 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38722, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum106 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum106 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum106 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38723, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum107 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum107 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum107 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38724, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140116) =
      [(38722, 2), (38723, 2), (38724, 2)])

/-- Fully split scalar CSR row 140117, above 464663. -/
theorem row_140117 : ordinaryPi (FullData.A.row (140117 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 464663) := ⟨Elkies28.K28Q053.datum115.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140117 : Fin 149155) 464663
    Elkies28.K28Q053.datum115.translatedRoot Elkies28.K28Q053.datum116.translatedRoot Elkies28.K28Q053.datum117.translatedRoot
    Elkies28.K28Q053.datum115.exponent Elkies28.K28Q053.datum116.exponent Elkies28.K28Q053.datum117.exponent
    Elkies28.K28Q053.datum115.root Elkies28.K28Q053.datum116.root Elkies28.K28Q053.datum117.root
    38732 38733 38734
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum115 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum115 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum115 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38732, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum116 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum116 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum116 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38733, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum117 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum117 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum117 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38734, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140117) =
      [(38732, 2), (38733, 2), (38734, 2)])

/-- Fully split scalar CSR row 140118, above 464687. -/
theorem row_140118 : ordinaryPi (FullData.A.row (140118 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 464687) := ⟨Elkies28.K28Q053.datum118.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140118 : Fin 149155) 464687
    Elkies28.K28Q053.datum118.translatedRoot Elkies28.K28Q053.datum119.translatedRoot Elkies28.K28Q053.datum120.translatedRoot
    Elkies28.K28Q053.datum118.exponent Elkies28.K28Q053.datum119.exponent Elkies28.K28Q053.datum120.exponent
    Elkies28.K28Q053.datum118.root Elkies28.K28Q053.datum119.root Elkies28.K28Q053.datum120.root
    38735 38736 38737
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum118 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum118 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum118 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38735, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum119 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum119 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum119 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38736, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum120 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum120 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum120 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38737, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140118) =
      [(38735, 2), (38736, 2), (38737, 2)])

/-- Fully split scalar CSR row 140119, above 464749. -/
theorem row_140119 : ordinaryPi (FullData.A.row (140119 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 464749) := ⟨Elkies28.K28Q053.datum123.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140119 : Fin 149155) 464749
    Elkies28.K28Q053.datum123.translatedRoot Elkies28.K28Q053.datum124.translatedRoot Elkies28.K28Q053.datum125.translatedRoot
    Elkies28.K28Q053.datum123.exponent Elkies28.K28Q053.datum124.exponent Elkies28.K28Q053.datum125.exponent
    Elkies28.K28Q053.datum123.root Elkies28.K28Q053.datum124.root Elkies28.K28Q053.datum125.root
    38740 38741 38742
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum123 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum123 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum123 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38740, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum124 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum124 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum124 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38741, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum125 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum125 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum125 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38742, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140119) =
      [(38740, 2), (38741, 2), (38742, 2)])

/-- Fully split scalar CSR row 140120, above 464897. -/
theorem row_140120 : ordinaryPi (FullData.A.row (140120 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 464897) := ⟨Elkies28.K28Q053.datum132.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140120 : Fin 149155) 464897
    Elkies28.K28Q053.datum132.translatedRoot Elkies28.K28Q053.datum133.translatedRoot Elkies28.K28Q053.datum134.translatedRoot
    Elkies28.K28Q053.datum132.exponent Elkies28.K28Q053.datum133.exponent Elkies28.K28Q053.datum134.exponent
    Elkies28.K28Q053.datum132.root Elkies28.K28Q053.datum133.root Elkies28.K28Q053.datum134.root
    38749 38750 38751
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum132 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum132 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum132 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38749, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum133 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum133 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum133 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38750, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum134 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum134 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum134 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38751, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140120) =
      [(38749, 2), (38750, 2), (38751, 2)])

/-- Fully split scalar CSR row 140121, above 465011. -/
theorem row_140121 : ordinaryPi (FullData.A.row (140121 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 465011) := ⟨Elkies28.K28Q053.datum142.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140121 : Fin 149155) 465011
    Elkies28.K28Q053.datum142.translatedRoot Elkies28.K28Q053.datum143.translatedRoot Elkies28.K28Q053.datum144.translatedRoot
    Elkies28.K28Q053.datum142.exponent Elkies28.K28Q053.datum143.exponent Elkies28.K28Q053.datum144.exponent
    Elkies28.K28Q053.datum142.root Elkies28.K28Q053.datum143.root Elkies28.K28Q053.datum144.root
    38759 38760 38761
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum142 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum142 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum142 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38759, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum143 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum143 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum143 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38760, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum144 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum144 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum144 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38761, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140121) =
      [(38759, 2), (38760, 2), (38761, 2)])

/-- Fully split scalar CSR row 140122, above 465019. -/
theorem row_140122 : ordinaryPi (FullData.A.row (140122 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 465019) := ⟨Elkies28.K28Q053.datum145.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140122 : Fin 149155) 465019
    Elkies28.K28Q053.datum145.translatedRoot Elkies28.K28Q053.datum146.translatedRoot Elkies28.K28Q053.datum147.translatedRoot
    Elkies28.K28Q053.datum145.exponent Elkies28.K28Q053.datum146.exponent Elkies28.K28Q053.datum147.exponent
    Elkies28.K28Q053.datum145.root Elkies28.K28Q053.datum146.root Elkies28.K28Q053.datum147.root
    38762 38763 38764
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum145 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum145 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum145 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38762, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum146 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum146 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum146 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38763, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum147 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum147 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum147 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38764, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140122) =
      [(38762, 2), (38763, 2), (38764, 2)])

/-- Fully split scalar CSR row 140123, above 465041. -/
theorem row_140123 : ordinaryPi (FullData.A.row (140123 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 465041) := ⟨Elkies28.K28Q053.datum148.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140123 : Fin 149155) 465041
    Elkies28.K28Q053.datum148.translatedRoot Elkies28.K28Q053.datum149.translatedRoot Elkies28.K28Q053.datum150.translatedRoot
    Elkies28.K28Q053.datum148.exponent Elkies28.K28Q053.datum149.exponent Elkies28.K28Q053.datum150.exponent
    Elkies28.K28Q053.datum148.root Elkies28.K28Q053.datum149.root Elkies28.K28Q053.datum150.root
    38765 38766 38767
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum148 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum148 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum148 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38765, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum149 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum149 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum149 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38766, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum150 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum150 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum150 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38767, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140123) =
      [(38765, 2), (38766, 2), (38767, 2)])

/-- Fully split scalar CSR row 140124, above 465071. -/
theorem row_140124 : ordinaryPi (FullData.A.row (140124 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 465071) := ⟨Elkies28.K28Q053.datum151.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140124 : Fin 149155) 465071
    Elkies28.K28Q053.datum151.translatedRoot Elkies28.K28Q053.datum152.translatedRoot Elkies28.K28Q053.datum153.translatedRoot
    Elkies28.K28Q053.datum151.exponent Elkies28.K28Q053.datum152.exponent Elkies28.K28Q053.datum153.exponent
    Elkies28.K28Q053.datum151.root Elkies28.K28Q053.datum152.root Elkies28.K28Q053.datum153.root
    38768 38769 38770
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum151 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum151 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum151 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38768, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum152 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum152 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum152 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38769, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum153 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum153 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum153 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38770, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140124) =
      [(38768, 2), (38769, 2), (38770, 2)])

/-- Fully split scalar CSR row 140125, above 465169. -/
theorem row_140125 : ordinaryPi (FullData.A.row (140125 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 465169) := ⟨Elkies28.K28Q053.datum159.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140125 : Fin 149155) 465169
    Elkies28.K28Q053.datum159.translatedRoot Elkies28.K28Q053.datum160.translatedRoot Elkies28.K28Q053.datum161.translatedRoot
    Elkies28.K28Q053.datum159.exponent Elkies28.K28Q053.datum160.exponent Elkies28.K28Q053.datum161.exponent
    Elkies28.K28Q053.datum159.root Elkies28.K28Q053.datum160.root Elkies28.K28Q053.datum161.root
    38776 38777 38778
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum159 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum159 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum159 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38776, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum160 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum160 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum160 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38777, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum161 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum161 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum161 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38778, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140125) =
      [(38776, 2), (38777, 2), (38778, 2)])

/-- Fully split scalar CSR row 140126, above 465173. -/
theorem row_140126 : ordinaryPi (FullData.A.row (140126 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 465173) := ⟨Elkies28.K28Q053.datum162.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140126 : Fin 149155) 465173
    Elkies28.K28Q053.datum162.translatedRoot Elkies28.K28Q053.datum163.translatedRoot Elkies28.K28Q053.datum164.translatedRoot
    Elkies28.K28Q053.datum162.exponent Elkies28.K28Q053.datum163.exponent Elkies28.K28Q053.datum164.exponent
    Elkies28.K28Q053.datum162.root Elkies28.K28Q053.datum163.root Elkies28.K28Q053.datum164.root
    38779 38780 38781
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum162 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum162 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum162 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38779, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum163 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum163 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum163 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum164 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum164 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum164 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38781, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140126) =
      [(38779, 2), (38780, 2), (38781, 2)])

/-- Fully split scalar CSR row 140127, above 465211. -/
theorem row_140127 : ordinaryPi (FullData.A.row (140127 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 465211) := ⟨Elkies28.K28Q053.datum167.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140127 : Fin 149155) 465211
    Elkies28.K28Q053.datum167.translatedRoot Elkies28.K28Q053.datum168.translatedRoot Elkies28.K28Q053.datum169.translatedRoot
    Elkies28.K28Q053.datum167.exponent Elkies28.K28Q053.datum168.exponent Elkies28.K28Q053.datum169.exponent
    Elkies28.K28Q053.datum167.root Elkies28.K28Q053.datum168.root Elkies28.K28Q053.datum169.root
    38784 38785 38786
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum167 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum167 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum167 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38784, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum168 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum168 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum168 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38785, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum169 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum169 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum169 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38786, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140127) =
      [(38784, 2), (38785, 2), (38786, 2)])

/-- Fully split scalar CSR row 140128, above 465259. -/
theorem row_140128 : ordinaryPi (FullData.A.row (140128 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 465259) := ⟨Elkies28.K28Q053.datum170.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140128 : Fin 149155) 465259
    Elkies28.K28Q053.datum170.translatedRoot Elkies28.K28Q053.datum171.translatedRoot Elkies28.K28Q053.datum172.translatedRoot
    Elkies28.K28Q053.datum170.exponent Elkies28.K28Q053.datum171.exponent Elkies28.K28Q053.datum172.exponent
    Elkies28.K28Q053.datum170.root Elkies28.K28Q053.datum171.root Elkies28.K28Q053.datum172.root
    38787 38788 38789
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum170 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum170 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum170 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38787, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum171 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum171 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum171 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38788, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum172 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum172 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum172 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38789, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140128) =
      [(38787, 2), (38788, 2), (38789, 2)])

/-- Fully split scalar CSR row 140129, above 465271. -/
theorem row_140129 : ordinaryPi (FullData.A.row (140129 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 465271) := ⟨Elkies28.K28Q053.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140129 : Fin 149155) 465271
    Elkies28.K28Q053.datum173.translatedRoot Elkies28.K28Q053.datum174.translatedRoot Elkies28.K28Q053.datum175.translatedRoot
    Elkies28.K28Q053.datum173.exponent Elkies28.K28Q053.datum174.exponent Elkies28.K28Q053.datum175.exponent
    Elkies28.K28Q053.datum173.root Elkies28.K28Q053.datum174.root Elkies28.K28Q053.datum175.root
    38790 38791 38792
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum173 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum173 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum173 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38790, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum174 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum174 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum174 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38791, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum175 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum175 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum175 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38792, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140129) =
      [(38790, 2), (38791, 2), (38792, 2)])

/-- Fully split scalar CSR row 140130, above 465281. -/
theorem row_140130 : ordinaryPi (FullData.A.row (140130 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 465281) := ⟨Elkies28.K28Q053.datum177.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140130 : Fin 149155) 465281
    Elkies28.K28Q053.datum177.translatedRoot Elkies28.K28Q053.datum178.translatedRoot Elkies28.K28Q053.datum179.translatedRoot
    Elkies28.K28Q053.datum177.exponent Elkies28.K28Q053.datum178.exponent Elkies28.K28Q053.datum179.exponent
    Elkies28.K28Q053.datum177.root Elkies28.K28Q053.datum178.root Elkies28.K28Q053.datum179.root
    38794 38795 38796
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum177 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum177 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum177 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38794, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum178 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum178 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum178 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38795, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum179 ∈ Elkies28.K28C193.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum179 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum179 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38796, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140130) =
      [(38794, 2), (38795, 2), (38796, 2)])

/-- Fully split scalar CSR row 140131, above 465541. -/
theorem row_140131 : ordinaryPi (FullData.A.row (140131 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 465541) := ⟨Elkies28.K28Q053.datum190.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140131 : Fin 149155) 465541
    Elkies28.K28Q053.datum190.translatedRoot Elkies28.K28Q053.datum191.translatedRoot Elkies28.K28Q053.datum192.translatedRoot
    Elkies28.K28Q053.datum190.exponent Elkies28.K28Q053.datum191.exponent Elkies28.K28Q053.datum192.exponent
    Elkies28.K28Q053.datum190.root Elkies28.K28Q053.datum191.root Elkies28.K28Q053.datum192.root
    38807 38808 38809
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum190 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum190 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum190 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38807, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum191 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum191 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum191 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38808, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum192 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum192 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum192 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38809, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140131) =
      [(38807, 2), (38808, 2), (38809, 2)])

/-- Fully split scalar CSR row 140132, above 465587. -/
theorem row_140132 : ordinaryPi (FullData.A.row (140132 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 465587) := ⟨Elkies28.K28Q053.datum194.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140132 : Fin 149155) 465587
    Elkies28.K28Q053.datum194.translatedRoot Elkies28.K28Q053.datum195.translatedRoot Elkies28.K28Q053.datum196.translatedRoot
    Elkies28.K28Q053.datum194.exponent Elkies28.K28Q053.datum195.exponent Elkies28.K28Q053.datum196.exponent
    Elkies28.K28Q053.datum194.root Elkies28.K28Q053.datum195.root Elkies28.K28Q053.datum196.root
    38811 38812 38813
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum194 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum194 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum194 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38811, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum195 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum195 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum195 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38812, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum196 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum196 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum196 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38813, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140132) =
      [(38811, 2), (38812, 2), (38813, 2)])

/-- Fully split scalar CSR row 140133, above 465643. -/
theorem row_140133 : ordinaryPi (FullData.A.row (140133 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 465643) := ⟨Elkies28.K28Q053.datum198.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140133 : Fin 149155) 465643
    Elkies28.K28Q053.datum198.translatedRoot Elkies28.K28Q053.datum199.translatedRoot Elkies28.K28Q053.datum200.translatedRoot
    Elkies28.K28Q053.datum198.exponent Elkies28.K28Q053.datum199.exponent Elkies28.K28Q053.datum200.exponent
    Elkies28.K28Q053.datum198.root Elkies28.K28Q053.datum199.root Elkies28.K28Q053.datum200.root
    38815 38816 38817
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum198 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum198 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum198 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38815, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum199 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum199 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum199 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38816, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum200 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum200 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum200 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38817, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140133) =
      [(38815, 2), (38816, 2), (38817, 2)])

/-- Fully split scalar CSR row 140134, above 465679. -/
theorem row_140134 : ordinaryPi (FullData.A.row (140134 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 465679) := ⟨Elkies28.K28Q053.datum202.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140134 : Fin 149155) 465679
    Elkies28.K28Q053.datum202.translatedRoot Elkies28.K28Q053.datum203.translatedRoot Elkies28.K28Q053.datum204.translatedRoot
    Elkies28.K28Q053.datum202.exponent Elkies28.K28Q053.datum203.exponent Elkies28.K28Q053.datum204.exponent
    Elkies28.K28Q053.datum202.root Elkies28.K28Q053.datum203.root Elkies28.K28Q053.datum204.root
    38819 38820 38821
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum202 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum202 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum202 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38819, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum203 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum203 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum203 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38820, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum204 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum204 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum204 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38821, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140134) =
      [(38819, 2), (38820, 2), (38821, 2)])

/-- Fully split scalar CSR row 140135, above 465781. -/
theorem row_140135 : ordinaryPi (FullData.A.row (140135 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 465781) := ⟨Elkies28.K28Q053.datum208.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140135 : Fin 149155) 465781
    Elkies28.K28Q053.datum208.translatedRoot Elkies28.K28Q053.datum209.translatedRoot Elkies28.K28Q053.datum210.translatedRoot
    Elkies28.K28Q053.datum208.exponent Elkies28.K28Q053.datum209.exponent Elkies28.K28Q053.datum210.exponent
    Elkies28.K28Q053.datum208.root Elkies28.K28Q053.datum209.root Elkies28.K28Q053.datum210.root
    38825 38826 38827
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum208 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum208 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum208 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38825, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum209 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum209 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum209 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38826, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum210 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum210 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum210 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38827, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140135) =
      [(38825, 2), (38826, 2), (38827, 2)])

/-- Fully split scalar CSR row 140136, above 465893. -/
theorem row_140136 : ordinaryPi (FullData.A.row (140136 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 465893) := ⟨Elkies28.K28Q053.datum213.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140136 : Fin 149155) 465893
    Elkies28.K28Q053.datum213.translatedRoot Elkies28.K28Q053.datum214.translatedRoot Elkies28.K28Q053.datum215.translatedRoot
    Elkies28.K28Q053.datum213.exponent Elkies28.K28Q053.datum214.exponent Elkies28.K28Q053.datum215.exponent
    Elkies28.K28Q053.datum213.root Elkies28.K28Q053.datum214.root Elkies28.K28Q053.datum215.root
    38830 38831 38832
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum213 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum213 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum213 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38830, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum214 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum214 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum214 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38831, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum215 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum215 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum215 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38832, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140136) =
      [(38830, 2), (38831, 2), (38832, 2)])

/-- Fully split scalar CSR row 140137, above 465901. -/
theorem row_140137 : ordinaryPi (FullData.A.row (140137 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 465901) := ⟨Elkies28.K28Q053.datum216.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140137 : Fin 149155) 465901
    Elkies28.K28Q053.datum216.translatedRoot Elkies28.K28Q053.datum217.translatedRoot Elkies28.K28Q053.datum218.translatedRoot
    Elkies28.K28Q053.datum216.exponent Elkies28.K28Q053.datum217.exponent Elkies28.K28Q053.datum218.exponent
    Elkies28.K28Q053.datum216.root Elkies28.K28Q053.datum217.root Elkies28.K28Q053.datum218.root
    38833 38834 38835
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum216 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum216 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum216 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum217 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum217 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum217 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38834, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum218 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum218 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum218 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38835, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140137) =
      [(38833, 2), (38834, 2), (38835, 2)])

/-- Fully split scalar CSR row 140138, above 466019. -/
theorem row_140138 : ordinaryPi (FullData.A.row (140138 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 466019) := ⟨Elkies28.K28Q053.datum224.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140138 : Fin 149155) 466019
    Elkies28.K28Q053.datum224.translatedRoot Elkies28.K28Q053.datum225.translatedRoot Elkies28.K28Q053.datum226.translatedRoot
    Elkies28.K28Q053.datum224.exponent Elkies28.K28Q053.datum225.exponent Elkies28.K28Q053.datum226.exponent
    Elkies28.K28Q053.datum224.root Elkies28.K28Q053.datum225.root Elkies28.K28Q053.datum226.root
    38841 38842 38843
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum224 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum224 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum224 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38841, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum225 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum225 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum225 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38842, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum226 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum226 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum226 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38843, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140138) =
      [(38841, 2), (38842, 2), (38843, 2)])

/-- Fully split scalar CSR row 140139, above 466087. -/
theorem row_140139 : ordinaryPi (FullData.A.row (140139 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 466087) := ⟨Elkies28.K28Q053.datum231.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140139 : Fin 149155) 466087
    Elkies28.K28Q053.datum231.translatedRoot Elkies28.K28Q053.datum232.translatedRoot Elkies28.K28Q053.datum233.translatedRoot
    Elkies28.K28Q053.datum231.exponent Elkies28.K28Q053.datum232.exponent Elkies28.K28Q053.datum233.exponent
    Elkies28.K28Q053.datum231.root Elkies28.K28Q053.datum232.root Elkies28.K28Q053.datum233.root
    38848 38849 38850
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum231 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum231 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum231 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38848, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum232 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum232 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum232 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum233 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum233 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum233 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38850, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140139) =
      [(38848, 2), (38849, 2), (38850, 2)])

/-- Fully split scalar CSR row 140140, above 466121. -/
theorem row_140140 : ordinaryPi (FullData.A.row (140140 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 466121) := ⟨Elkies28.K28Q053.datum234.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140140 : Fin 149155) 466121
    Elkies28.K28Q053.datum234.translatedRoot Elkies28.K28Q053.datum235.translatedRoot Elkies28.K28Q053.datum236.translatedRoot
    Elkies28.K28Q053.datum234.exponent Elkies28.K28Q053.datum235.exponent Elkies28.K28Q053.datum236.exponent
    Elkies28.K28Q053.datum234.root Elkies28.K28Q053.datum235.root Elkies28.K28Q053.datum236.root
    38851 38852 38853
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum234 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum234 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum234 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38851, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum235 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum235 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum235 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38852, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum236 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum236 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum236 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38853, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140140) =
      [(38851, 2), (38852, 2), (38853, 2)])

/-- Fully split scalar CSR row 140141, above 466139. -/
theorem row_140141 : ordinaryPi (FullData.A.row (140141 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 466139) := ⟨Elkies28.K28Q053.datum237.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140141 : Fin 149155) 466139
    Elkies28.K28Q053.datum237.translatedRoot Elkies28.K28Q053.datum238.translatedRoot Elkies28.K28Q053.datum239.translatedRoot
    Elkies28.K28Q053.datum237.exponent Elkies28.K28Q053.datum238.exponent Elkies28.K28Q053.datum239.exponent
    Elkies28.K28Q053.datum237.root Elkies28.K28Q053.datum238.root Elkies28.K28Q053.datum239.root
    38854 38855 38856
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum237 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum237 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum237 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38854, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum238 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum238 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum238 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38855, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum239 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum239 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum239 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38856, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140141) =
      [(38854, 2), (38855, 2), (38856, 2)])

/-- Fully split scalar CSR row 140142, above 466331. -/
theorem row_140142 : ordinaryPi (FullData.A.row (140142 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 466331) := ⟨Elkies28.K28Q053.datum249.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140142 : Fin 149155) 466331
    Elkies28.K28Q053.datum249.translatedRoot Elkies28.K28Q053.datum250.translatedRoot Elkies28.K28Q053.datum251.translatedRoot
    Elkies28.K28Q053.datum249.exponent Elkies28.K28Q053.datum250.exponent Elkies28.K28Q053.datum251.exponent
    Elkies28.K28Q053.datum249.root Elkies28.K28Q053.datum250.root Elkies28.K28Q053.datum251.root
    38866 38867 38868
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum249 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum249 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum249 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38866, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum250 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum250 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum250 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38867, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum251 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum251 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum251 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38868, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140142) =
      [(38866, 2), (38867, 2), (38868, 2)])

/-- Fully split scalar CSR row 140143, above 466537. -/
theorem row_140143 : ordinaryPi (FullData.A.row (140143 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 466537) := ⟨Elkies28.K28Q053.datum260.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140143 : Fin 149155) 466537
    Elkies28.K28Q053.datum260.translatedRoot Elkies28.K28Q053.datum261.translatedRoot Elkies28.K28Q053.datum262.translatedRoot
    Elkies28.K28Q053.datum260.exponent Elkies28.K28Q053.datum261.exponent Elkies28.K28Q053.datum262.exponent
    Elkies28.K28Q053.datum260.root Elkies28.K28Q053.datum261.root Elkies28.K28Q053.datum262.root
    38877 38878 38879
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum260 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum260 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum260 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38877, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum261 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum261 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum261 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38878, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum262 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum262 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum262 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38879, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140143) =
      [(38877, 2), (38878, 2), (38879, 2)])

/-- Fully split scalar CSR row 140144, above 466717. -/
theorem row_140144 : ordinaryPi (FullData.A.row (140144 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 466717) := ⟨Elkies28.K28Q053.datum270.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140144 : Fin 149155) 466717
    Elkies28.K28Q053.datum270.translatedRoot Elkies28.K28Q053.datum271.translatedRoot Elkies28.K28Q053.datum272.translatedRoot
    Elkies28.K28Q053.datum270.exponent Elkies28.K28Q053.datum271.exponent Elkies28.K28Q053.datum272.exponent
    Elkies28.K28Q053.datum270.root Elkies28.K28Q053.datum271.root Elkies28.K28Q053.datum272.root
    38887 38888 38889
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum270 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum270 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum270 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38887, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum271 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum271 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum271 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38888, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum272 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum272 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum272 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38889, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140144) =
      [(38887, 2), (38888, 2), (38889, 2)])

/-- Fully split scalar CSR row 140145, above 466729. -/
theorem row_140145 : ordinaryPi (FullData.A.row (140145 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 466729) := ⟨Elkies28.K28Q053.datum274.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140145 : Fin 149155) 466729
    Elkies28.K28Q053.datum274.translatedRoot Elkies28.K28Q053.datum275.translatedRoot Elkies28.K28Q053.datum276.translatedRoot
    Elkies28.K28Q053.datum274.exponent Elkies28.K28Q053.datum275.exponent Elkies28.K28Q053.datum276.exponent
    Elkies28.K28Q053.datum274.root Elkies28.K28Q053.datum275.root Elkies28.K28Q053.datum276.root
    38891 38892 38893
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum274 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum274 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum274 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38891, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum275 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum275 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum275 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38892, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum276 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum276 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum276 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38893, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140145) =
      [(38891, 2), (38892, 2), (38893, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
