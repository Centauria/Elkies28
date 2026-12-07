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
/-- Fully split scalar CSR row 136546, above 191297. -/
theorem row_136546 : ordinaryPi (FullData.A.row (136546 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 191297) := ⟨Elkies28.K28R086.datum111.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136546 : Fin 149155) 191297
    Elkies28.K28R086.datum111.translatedRoot Elkies28.K28R086.datum112.translatedRoot Elkies28.K28R086.datum113.translatedRoot
    Elkies28.K28R086.datum111.exponent Elkies28.K28R086.datum112.exponent Elkies28.K28R086.datum113.exponent
    Elkies28.K28R086.datum111.root Elkies28.K28R086.datum112.root Elkies28.K28R086.datum113.root
    17328 17329 17330
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum111 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum111 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum111 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17328, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum112 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum112 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum112 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17329, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum113 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum113 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum113 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17330, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136546) =
      [(17328, 2), (17329, 2), (17330, 2)])

/-- Fully split scalar CSR row 136547, above 191299. -/
theorem row_136547 : ordinaryPi (FullData.A.row (136547 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 191299) := ⟨Elkies28.K28R086.datum114.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136547 : Fin 149155) 191299
    Elkies28.K28R086.datum114.translatedRoot Elkies28.K28R086.datum115.translatedRoot Elkies28.K28R086.datum116.translatedRoot
    Elkies28.K28R086.datum114.exponent Elkies28.K28R086.datum115.exponent Elkies28.K28R086.datum116.exponent
    Elkies28.K28R086.datum114.root Elkies28.K28R086.datum115.root Elkies28.K28R086.datum116.root
    17331 17332 17333
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum114 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum114 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum114 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17331, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum115 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum115 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum115 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17332, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum116 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum116 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum116 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17333, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136547) =
      [(17331, 2), (17332, 2), (17333, 2)])

/-- Fully split scalar CSR row 136548, above 191537. -/
theorem row_136548 : ordinaryPi (FullData.A.row (136548 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 191537) := ⟨Elkies28.K28R086.datum131.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136548 : Fin 149155) 191537
    Elkies28.K28R086.datum131.translatedRoot Elkies28.K28R086.datum132.translatedRoot Elkies28.K28R086.datum133.translatedRoot
    Elkies28.K28R086.datum131.exponent Elkies28.K28R086.datum132.exponent Elkies28.K28R086.datum133.exponent
    Elkies28.K28R086.datum131.root Elkies28.K28R086.datum132.root Elkies28.K28R086.datum133.root
    17348 17349 17350
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum131 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum131 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum131 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17348, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum132 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum132 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum132 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17349, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum133 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum133 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum133 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17350, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136548) =
      [(17348, 2), (17349, 2), (17350, 2)])

/-- Fully split scalar CSR row 136549, above 191621. -/
theorem row_136549 : ordinaryPi (FullData.A.row (136549 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 191621) := ⟨Elkies28.K28R086.datum137.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136549 : Fin 149155) 191621
    Elkies28.K28R086.datum137.translatedRoot Elkies28.K28R086.datum138.translatedRoot Elkies28.K28R086.datum139.translatedRoot
    Elkies28.K28R086.datum137.exponent Elkies28.K28R086.datum138.exponent Elkies28.K28R086.datum139.exponent
    Elkies28.K28R086.datum137.root Elkies28.K28R086.datum138.root Elkies28.K28R086.datum139.root
    17354 17355 17356
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum137 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum137 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum137 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17354, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum138 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum138 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum138 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17355, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum139 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum139 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum139 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17356, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136549) =
      [(17354, 2), (17355, 2), (17356, 2)])

/-- Fully split scalar CSR row 136550, above 191669. -/
theorem row_136550 : ordinaryPi (FullData.A.row (136550 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 191669) := ⟨Elkies28.K28R086.datum141.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136550 : Fin 149155) 191669
    Elkies28.K28R086.datum141.translatedRoot Elkies28.K28R086.datum142.translatedRoot Elkies28.K28R086.datum143.translatedRoot
    Elkies28.K28R086.datum141.exponent Elkies28.K28R086.datum142.exponent Elkies28.K28R086.datum143.exponent
    Elkies28.K28R086.datum141.root Elkies28.K28R086.datum142.root Elkies28.K28R086.datum143.root
    17358 17359 17360
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum141 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum141 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum141 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17358, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum142 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum142 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum142 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17359, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum143 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum143 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum143 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17360, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136550) =
      [(17358, 2), (17359, 2), (17360, 2)])

/-- Fully split scalar CSR row 136551, above 191791. -/
theorem row_136551 : ordinaryPi (FullData.A.row (136551 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 191791) := ⟨Elkies28.K28R086.datum152.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136551 : Fin 149155) 191791
    Elkies28.K28R086.datum152.translatedRoot Elkies28.K28R086.datum153.translatedRoot Elkies28.K28R086.datum154.translatedRoot
    Elkies28.K28R086.datum152.exponent Elkies28.K28R086.datum153.exponent Elkies28.K28R086.datum154.exponent
    Elkies28.K28R086.datum152.root Elkies28.K28R086.datum153.root Elkies28.K28R086.datum154.root
    17369 17370 17371
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum152 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum152 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum152 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17369, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum153 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum153 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum153 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17370, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum154 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum154 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum154 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17371, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136551) =
      [(17369, 2), (17370, 2), (17371, 2)])

/-- Fully split scalar CSR row 136552, above 191827. -/
theorem row_136552 : ordinaryPi (FullData.A.row (136552 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 191827) := ⟨Elkies28.K28R086.datum157.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136552 : Fin 149155) 191827
    Elkies28.K28R086.datum157.translatedRoot Elkies28.K28R086.datum158.translatedRoot Elkies28.K28R086.datum159.translatedRoot
    Elkies28.K28R086.datum157.exponent Elkies28.K28R086.datum158.exponent Elkies28.K28R086.datum159.exponent
    Elkies28.K28R086.datum157.root Elkies28.K28R086.datum158.root Elkies28.K28R086.datum159.root
    17374 17375 17376
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum157 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum157 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum157 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17374, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum158 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum158 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum158 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17375, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum159 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum159 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum159 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17376, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136552) =
      [(17374, 2), (17375, 2), (17376, 2)])

/-- Fully split scalar CSR row 136553, above 191899. -/
theorem row_136553 : ordinaryPi (FullData.A.row (136553 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 191899) := ⟨Elkies28.K28R086.datum161.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136553 : Fin 149155) 191899
    Elkies28.K28R086.datum161.translatedRoot Elkies28.K28R086.datum162.translatedRoot Elkies28.K28R086.datum163.translatedRoot
    Elkies28.K28R086.datum161.exponent Elkies28.K28R086.datum162.exponent Elkies28.K28R086.datum163.exponent
    Elkies28.K28R086.datum161.root Elkies28.K28R086.datum162.root Elkies28.K28R086.datum163.root
    17378 17379 17380
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum161 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum161 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum161 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17378, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum162 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum162 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum162 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17379, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum163 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum163 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum163 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17380, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136553) =
      [(17378, 2), (17379, 2), (17380, 2)])

/-- Fully split scalar CSR row 136554, above 192037. -/
theorem row_136554 : ordinaryPi (FullData.A.row (136554 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 192037) := ⟨Elkies28.K28R086.datum171.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136554 : Fin 149155) 192037
    Elkies28.K28R086.datum171.translatedRoot Elkies28.K28R086.datum172.translatedRoot Elkies28.K28R086.datum173.translatedRoot
    Elkies28.K28R086.datum171.exponent Elkies28.K28R086.datum172.exponent Elkies28.K28R086.datum173.exponent
    Elkies28.K28R086.datum171.root Elkies28.K28R086.datum172.root Elkies28.K28R086.datum173.root
    17388 17389 17390
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum171 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum171 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum171 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17388, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum172 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum172 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum172 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17389, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum173 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum173 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum173 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17390, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136554) =
      [(17388, 2), (17389, 2), (17390, 2)])

/-- Fully split scalar CSR row 136555, above 192103. -/
theorem row_136555 : ordinaryPi (FullData.A.row (136555 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 192103) := ⟨Elkies28.K28R086.datum174.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136555 : Fin 149155) 192103
    Elkies28.K28R086.datum174.translatedRoot Elkies28.K28R086.datum175.translatedRoot Elkies28.K28R086.datum176.translatedRoot
    Elkies28.K28R086.datum174.exponent Elkies28.K28R086.datum175.exponent Elkies28.K28R086.datum176.exponent
    Elkies28.K28R086.datum174.root Elkies28.K28R086.datum175.root Elkies28.K28R086.datum176.root
    17391 17392 17393
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum174 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum174 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum174 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17391, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum175 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum175 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum175 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17392, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum176 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum176 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum176 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17393, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136555) =
      [(17391, 2), (17392, 2), (17393, 2)])

/-- Fully split scalar CSR row 136556, above 192191. -/
theorem row_136556 : ordinaryPi (FullData.A.row (136556 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 192191) := ⟨Elkies28.K28R086.datum182.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136556 : Fin 149155) 192191
    Elkies28.K28R086.datum182.translatedRoot Elkies28.K28R086.datum183.translatedRoot Elkies28.K28R086.datum184.translatedRoot
    Elkies28.K28R086.datum182.exponent Elkies28.K28R086.datum183.exponent Elkies28.K28R086.datum184.exponent
    Elkies28.K28R086.datum182.root Elkies28.K28R086.datum183.root Elkies28.K28R086.datum184.root
    17399 17400 17401
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum182 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum182 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum182 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17399, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum183 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum183 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum183 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17400, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum184 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum184 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum184 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17401, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136556) =
      [(17399, 2), (17400, 2), (17401, 2)])

/-- Fully split scalar CSR row 136557, above 192343. -/
theorem row_136557 : ordinaryPi (FullData.A.row (136557 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 192343) := ⟨Elkies28.K28R086.datum193.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136557 : Fin 149155) 192343
    Elkies28.K28R086.datum193.translatedRoot Elkies28.K28R086.datum194.translatedRoot Elkies28.K28R086.datum195.translatedRoot
    Elkies28.K28R086.datum193.exponent Elkies28.K28R086.datum194.exponent Elkies28.K28R086.datum195.exponent
    Elkies28.K28R086.datum193.root Elkies28.K28R086.datum194.root Elkies28.K28R086.datum195.root
    17410 17411 17412
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum193 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum193 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum193 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17410, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum194 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum194 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum194 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17411, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum195 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum195 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum195 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17412, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136557) =
      [(17410, 2), (17411, 2), (17412, 2)])

/-- Fully split scalar CSR row 136558, above 192391. -/
theorem row_136558 : ordinaryPi (FullData.A.row (136558 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 192391) := ⟨Elkies28.K28R086.datum199.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136558 : Fin 149155) 192391
    Elkies28.K28R086.datum199.translatedRoot Elkies28.K28Q000.datum000.translatedRoot Elkies28.K28Q000.datum001.translatedRoot
    Elkies28.K28R086.datum199.exponent Elkies28.K28Q000.datum000.exponent Elkies28.K28Q000.datum001.exponent
    Elkies28.K28R086.datum199.root Elkies28.K28Q000.datum000.root Elkies28.K28Q000.datum001.root
    17416 17417 17418
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum199 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum199 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum199 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17416, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum000 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum000 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum000 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17417, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum001 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum001 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum001 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17418, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136558) =
      [(17416, 2), (17417, 2), (17418, 2)])

/-- Fully split scalar CSR row 136559, above 192497. -/
theorem row_136559 : ordinaryPi (FullData.A.row (136559 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 192497) := ⟨Elkies28.K28Q000.datum004.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136559 : Fin 149155) 192497
    Elkies28.K28Q000.datum004.translatedRoot Elkies28.K28Q000.datum005.translatedRoot Elkies28.K28Q000.datum006.translatedRoot
    Elkies28.K28Q000.datum004.exponent Elkies28.K28Q000.datum005.exponent Elkies28.K28Q000.datum006.exponent
    Elkies28.K28Q000.datum004.root Elkies28.K28Q000.datum005.root Elkies28.K28Q000.datum006.root
    17421 17422 17423
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum004 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum004 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum004 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17421, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum005 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum005 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum005 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17422, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum006 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum006 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum006 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17423, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136559) =
      [(17421, 2), (17422, 2), (17423, 2)])

/-- Fully split scalar CSR row 136560, above 192613. -/
theorem row_136560 : ordinaryPi (FullData.A.row (136560 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 192613) := ⟨Elkies28.K28Q000.datum012.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136560 : Fin 149155) 192613
    Elkies28.K28Q000.datum012.translatedRoot Elkies28.K28Q000.datum013.translatedRoot Elkies28.K28Q000.datum014.translatedRoot
    Elkies28.K28Q000.datum012.exponent Elkies28.K28Q000.datum013.exponent Elkies28.K28Q000.datum014.exponent
    Elkies28.K28Q000.datum012.root Elkies28.K28Q000.datum013.root Elkies28.K28Q000.datum014.root
    17429 17430 17431
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum012 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum012 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum012 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17429, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum013 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum013 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum013 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17430, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum014 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum014 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum014 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17431, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136560) =
      [(17429, 2), (17430, 2), (17431, 2)])

/-- Fully split scalar CSR row 136561, above 192799. -/
theorem row_136561 : ordinaryPi (FullData.A.row (136561 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 192799) := ⟨Elkies28.K28Q000.datum021.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136561 : Fin 149155) 192799
    Elkies28.K28Q000.datum021.translatedRoot Elkies28.K28Q000.datum022.translatedRoot Elkies28.K28Q000.datum023.translatedRoot
    Elkies28.K28Q000.datum021.exponent Elkies28.K28Q000.datum022.exponent Elkies28.K28Q000.datum023.exponent
    Elkies28.K28Q000.datum021.root Elkies28.K28Q000.datum022.root Elkies28.K28Q000.datum023.root
    17438 17439 17440
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum021 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum021 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum021 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17438, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum022 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum022 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum022 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17439, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum023 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum023 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum023 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17440, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136561) =
      [(17438, 2), (17439, 2), (17440, 2)])

/-- Fully split scalar CSR row 136562, above 192833. -/
theorem row_136562 : ordinaryPi (FullData.A.row (136562 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 192833) := ⟨Elkies28.K28Q000.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136562 : Fin 149155) 192833
    Elkies28.K28Q000.datum026.translatedRoot Elkies28.K28Q000.datum027.translatedRoot Elkies28.K28Q000.datum028.translatedRoot
    Elkies28.K28Q000.datum026.exponent Elkies28.K28Q000.datum027.exponent Elkies28.K28Q000.datum028.exponent
    Elkies28.K28Q000.datum026.root Elkies28.K28Q000.datum027.root Elkies28.K28Q000.datum028.root
    17443 17444 17445
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum026 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum026 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum026 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17443, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum027 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum027 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum027 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17444, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum028 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum028 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum028 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17445, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136562) =
      [(17443, 2), (17444, 2), (17445, 2)])

/-- Fully split scalar CSR row 136563, above 192883. -/
theorem row_136563 : ordinaryPi (FullData.A.row (136563 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 192883) := ⟨Elkies28.K28Q000.datum031.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136563 : Fin 149155) 192883
    Elkies28.K28Q000.datum031.translatedRoot Elkies28.K28Q000.datum032.translatedRoot Elkies28.K28Q000.datum033.translatedRoot
    Elkies28.K28Q000.datum031.exponent Elkies28.K28Q000.datum032.exponent Elkies28.K28Q000.datum033.exponent
    Elkies28.K28Q000.datum031.root Elkies28.K28Q000.datum032.root Elkies28.K28Q000.datum033.root
    17448 17449 17450
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum031 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum031 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum031 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17448, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum032 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum032 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum032 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17449, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum033 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum033 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum033 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17450, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136563) =
      [(17448, 2), (17449, 2), (17450, 2)])

/-- Fully split scalar CSR row 136564, above 192887. -/
theorem row_136564 : ordinaryPi (FullData.A.row (136564 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 192887) := ⟨Elkies28.K28Q000.datum034.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136564 : Fin 149155) 192887
    Elkies28.K28Q000.datum034.translatedRoot Elkies28.K28Q000.datum035.translatedRoot Elkies28.K28Q000.datum036.translatedRoot
    Elkies28.K28Q000.datum034.exponent Elkies28.K28Q000.datum035.exponent Elkies28.K28Q000.datum036.exponent
    Elkies28.K28Q000.datum034.root Elkies28.K28Q000.datum035.root Elkies28.K28Q000.datum036.root
    17451 17452 17453
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum034 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum034 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum034 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17451, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum035 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum035 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum035 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17452, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum036 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum036 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum036 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17453, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136564) =
      [(17451, 2), (17452, 2), (17453, 2)])

/-- Fully split scalar CSR row 136565, above 192971. -/
theorem row_136565 : ordinaryPi (FullData.A.row (136565 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 192971) := ⟨Elkies28.K28Q000.datum040.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136565 : Fin 149155) 192971
    Elkies28.K28Q000.datum040.translatedRoot Elkies28.K28Q000.datum041.translatedRoot Elkies28.K28Q000.datum042.translatedRoot
    Elkies28.K28Q000.datum040.exponent Elkies28.K28Q000.datum041.exponent Elkies28.K28Q000.datum042.exponent
    Elkies28.K28Q000.datum040.root Elkies28.K28Q000.datum041.root Elkies28.K28Q000.datum042.root
    17457 17458 17459
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum040 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum040 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum040 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17457, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum041 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum041 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum041 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17458, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum042 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum042 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum042 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17459, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136565) =
      [(17457, 2), (17458, 2), (17459, 2)])

/-- Fully split scalar CSR row 136566, above 192977. -/
theorem row_136566 : ordinaryPi (FullData.A.row (136566 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 192977) := ⟨Elkies28.K28Q000.datum043.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136566 : Fin 149155) 192977
    Elkies28.K28Q000.datum043.translatedRoot Elkies28.K28Q000.datum044.translatedRoot Elkies28.K28Q000.datum045.translatedRoot
    Elkies28.K28Q000.datum043.exponent Elkies28.K28Q000.datum044.exponent Elkies28.K28Q000.datum045.exponent
    Elkies28.K28Q000.datum043.root Elkies28.K28Q000.datum044.root Elkies28.K28Q000.datum045.root
    17460 17461 17462
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum043 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum043 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum043 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17460, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum044 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum044 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum044 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17461, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum045 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum045 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum045 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17462, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136566) =
      [(17460, 2), (17461, 2), (17462, 2)])

/-- Fully split scalar CSR row 136567, above 193153. -/
theorem row_136567 : ordinaryPi (FullData.A.row (136567 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 193153) := ⟨Elkies28.K28Q000.datum054.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136567 : Fin 149155) 193153
    Elkies28.K28Q000.datum054.translatedRoot Elkies28.K28Q000.datum055.translatedRoot Elkies28.K28Q000.datum056.translatedRoot
    Elkies28.K28Q000.datum054.exponent Elkies28.K28Q000.datum055.exponent Elkies28.K28Q000.datum056.exponent
    Elkies28.K28Q000.datum054.root Elkies28.K28Q000.datum055.root Elkies28.K28Q000.datum056.root
    17471 17472 17473
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum054 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum054 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum054 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17471, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum055 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum055 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum055 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17472, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum056 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum056 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum056 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17473, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136567) =
      [(17471, 2), (17472, 2), (17473, 2)])

/-- Fully split scalar CSR row 136568, above 193181. -/
theorem row_136568 : ordinaryPi (FullData.A.row (136568 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 193181) := ⟨Elkies28.K28Q000.datum058.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136568 : Fin 149155) 193181
    Elkies28.K28Q000.datum058.translatedRoot Elkies28.K28Q000.datum059.translatedRoot Elkies28.K28Q000.datum060.translatedRoot
    Elkies28.K28Q000.datum058.exponent Elkies28.K28Q000.datum059.exponent Elkies28.K28Q000.datum060.exponent
    Elkies28.K28Q000.datum058.root Elkies28.K28Q000.datum059.root Elkies28.K28Q000.datum060.root
    17475 17476 17477
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum058 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum058 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum058 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17475, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum059 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum059 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum059 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17476, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum060 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum060 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum060 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17477, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136568) =
      [(17475, 2), (17476, 2), (17477, 2)])

/-- Fully split scalar CSR row 136569, above 193301. -/
theorem row_136569 : ordinaryPi (FullData.A.row (136569 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 193301) := ⟨Elkies28.K28Q000.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136569 : Fin 149155) 193301
    Elkies28.K28Q000.datum067.translatedRoot Elkies28.K28Q000.datum068.translatedRoot Elkies28.K28Q000.datum069.translatedRoot
    Elkies28.K28Q000.datum067.exponent Elkies28.K28Q000.datum068.exponent Elkies28.K28Q000.datum069.exponent
    Elkies28.K28Q000.datum067.root Elkies28.K28Q000.datum068.root Elkies28.K28Q000.datum069.root
    17484 17485 17486
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum067 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum067 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum067 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17484, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum068 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum068 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum068 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17485, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum069 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum069 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum069 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17486, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136569) =
      [(17484, 2), (17485, 2), (17486, 2)])

/-- Fully split scalar CSR row 136570, above 193337. -/
theorem row_136570 : ordinaryPi (FullData.A.row (136570 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 193337) := ⟨Elkies28.K28Q000.datum070.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136570 : Fin 149155) 193337
    Elkies28.K28Q000.datum070.translatedRoot Elkies28.K28Q000.datum071.translatedRoot Elkies28.K28Q000.datum072.translatedRoot
    Elkies28.K28Q000.datum070.exponent Elkies28.K28Q000.datum071.exponent Elkies28.K28Q000.datum072.exponent
    Elkies28.K28Q000.datum070.root Elkies28.K28Q000.datum071.root Elkies28.K28Q000.datum072.root
    17487 17488 17489
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum070 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum070 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum070 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17487, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum071 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum071 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum071 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17488, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum072 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum072 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum072 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17489, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136570) =
      [(17487, 2), (17488, 2), (17489, 2)])

/-- Fully split scalar CSR row 136571, above 193373. -/
theorem row_136571 : ordinaryPi (FullData.A.row (136571 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 193373) := ⟨Elkies28.K28Q000.datum074.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136571 : Fin 149155) 193373
    Elkies28.K28Q000.datum074.translatedRoot Elkies28.K28Q000.datum075.translatedRoot Elkies28.K28Q000.datum076.translatedRoot
    Elkies28.K28Q000.datum074.exponent Elkies28.K28Q000.datum075.exponent Elkies28.K28Q000.datum076.exponent
    Elkies28.K28Q000.datum074.root Elkies28.K28Q000.datum075.root Elkies28.K28Q000.datum076.root
    17491 17492 17493
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum074 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum074 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum074 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17491, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum075 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum075 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum075 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17492, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum076 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum076 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum076 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17493, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136571) =
      [(17491, 2), (17492, 2), (17493, 2)])

/-- Fully split scalar CSR row 136572, above 193619. -/
theorem row_136572 : ordinaryPi (FullData.A.row (136572 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 193619) := ⟨Elkies28.K28Q000.datum087.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136572 : Fin 149155) 193619
    Elkies28.K28Q000.datum087.translatedRoot Elkies28.K28Q000.datum088.translatedRoot Elkies28.K28Q000.datum089.translatedRoot
    Elkies28.K28Q000.datum087.exponent Elkies28.K28Q000.datum088.exponent Elkies28.K28Q000.datum089.exponent
    Elkies28.K28Q000.datum087.root Elkies28.K28Q000.datum088.root Elkies28.K28Q000.datum089.root
    17504 17505 17506
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum087 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum087 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum087 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17504, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum088 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum088 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum088 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17505, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum089 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum089 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum089 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17506, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136572) =
      [(17504, 2), (17505, 2), (17506, 2)])

/-- Fully split scalar CSR row 136573, above 193703. -/
theorem row_136573 : ordinaryPi (FullData.A.row (136573 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 193703) := ⟨Elkies28.K28Q000.datum093.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136573 : Fin 149155) 193703
    Elkies28.K28Q000.datum093.translatedRoot Elkies28.K28Q000.datum094.translatedRoot Elkies28.K28Q000.datum095.translatedRoot
    Elkies28.K28Q000.datum093.exponent Elkies28.K28Q000.datum094.exponent Elkies28.K28Q000.datum095.exponent
    Elkies28.K28Q000.datum093.root Elkies28.K28Q000.datum094.root Elkies28.K28Q000.datum095.root
    17510 17511 17512
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum093 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum093 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum093 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17510, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum094 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum094 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum094 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17511, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum095 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum095 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum095 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17512, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136573) =
      [(17510, 2), (17511, 2), (17512, 2)])

/-- Fully split scalar CSR row 136574, above 193727. -/
theorem row_136574 : ordinaryPi (FullData.A.row (136574 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 193727) := ⟨Elkies28.K28Q000.datum096.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136574 : Fin 149155) 193727
    Elkies28.K28Q000.datum096.translatedRoot Elkies28.K28Q000.datum097.translatedRoot Elkies28.K28Q000.datum098.translatedRoot
    Elkies28.K28Q000.datum096.exponent Elkies28.K28Q000.datum097.exponent Elkies28.K28Q000.datum098.exponent
    Elkies28.K28Q000.datum096.root Elkies28.K28Q000.datum097.root Elkies28.K28Q000.datum098.root
    17513 17514 17515
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum096 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum096 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum096 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17513, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum097 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum097 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum097 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17514, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum098 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum098 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum098 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17515, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136574) =
      [(17513, 2), (17514, 2), (17515, 2)])

/-- Fully split scalar CSR row 136575, above 193771. -/
theorem row_136575 : ordinaryPi (FullData.A.row (136575 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 193771) := ⟨Elkies28.K28Q000.datum100.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136575 : Fin 149155) 193771
    Elkies28.K28Q000.datum100.translatedRoot Elkies28.K28Q000.datum101.translatedRoot Elkies28.K28Q000.datum102.translatedRoot
    Elkies28.K28Q000.datum100.exponent Elkies28.K28Q000.datum101.exponent Elkies28.K28Q000.datum102.exponent
    Elkies28.K28Q000.datum100.root Elkies28.K28Q000.datum101.root Elkies28.K28Q000.datum102.root
    17517 17518 17519
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum100 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum100 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum100 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17517, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum101 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum101 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum101 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17518, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum102 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum102 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum102 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17519, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136575) =
      [(17517, 2), (17518, 2), (17519, 2)])

/-- Fully split scalar CSR row 136576, above 193957. -/
theorem row_136576 : ordinaryPi (FullData.A.row (136576 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 193957) := ⟨Elkies28.K28Q000.datum115.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136576 : Fin 149155) 193957
    Elkies28.K28Q000.datum115.translatedRoot Elkies28.K28Q000.datum116.translatedRoot Elkies28.K28Q000.datum117.translatedRoot
    Elkies28.K28Q000.datum115.exponent Elkies28.K28Q000.datum116.exponent Elkies28.K28Q000.datum117.exponent
    Elkies28.K28Q000.datum115.root Elkies28.K28Q000.datum116.root Elkies28.K28Q000.datum117.root
    17532 17533 17534
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum115 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum115 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum115 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17532, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum116 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum116 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum116 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17533, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum117 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum117 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum117 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17534, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136576) =
      [(17532, 2), (17533, 2), (17534, 2)])

/-- Fully split scalar CSR row 136577, above 194017. -/
theorem row_136577 : ordinaryPi (FullData.A.row (136577 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 194017) := ⟨Elkies28.K28Q000.datum120.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136577 : Fin 149155) 194017
    Elkies28.K28Q000.datum120.translatedRoot Elkies28.K28Q000.datum121.translatedRoot Elkies28.K28Q000.datum122.translatedRoot
    Elkies28.K28Q000.datum120.exponent Elkies28.K28Q000.datum121.exponent Elkies28.K28Q000.datum122.exponent
    Elkies28.K28Q000.datum120.root Elkies28.K28Q000.datum121.root Elkies28.K28Q000.datum122.root
    17537 17538 17539
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum120 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum120 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum120 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17537, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum121 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum121 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum121 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17538, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum122 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum122 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum122 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17539, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136577) =
      [(17537, 2), (17538, 2), (17539, 2)])

/-- Fully split scalar CSR row 136578, above 194431. -/
theorem row_136578 : ordinaryPi (FullData.A.row (136578 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 194431) := ⟨Elkies28.K28Q000.datum135.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136578 : Fin 149155) 194431
    Elkies28.K28Q000.datum135.translatedRoot Elkies28.K28Q000.datum136.translatedRoot Elkies28.K28Q000.datum137.translatedRoot
    Elkies28.K28Q000.datum135.exponent Elkies28.K28Q000.datum136.exponent Elkies28.K28Q000.datum137.exponent
    Elkies28.K28Q000.datum135.root Elkies28.K28Q000.datum136.root Elkies28.K28Q000.datum137.root
    17552 17553 17554
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum135 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum135 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum135 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17552, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum136 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum136 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum136 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17553, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum137 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum137 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum137 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17554, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136578) =
      [(17552, 2), (17553, 2), (17554, 2)])

/-- Fully split scalar CSR row 136579, above 194479. -/
theorem row_136579 : ordinaryPi (FullData.A.row (136579 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 194479) := ⟨Elkies28.K28Q000.datum140.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136579 : Fin 149155) 194479
    Elkies28.K28Q000.datum140.translatedRoot Elkies28.K28Q000.datum141.translatedRoot Elkies28.K28Q000.datum142.translatedRoot
    Elkies28.K28Q000.datum140.exponent Elkies28.K28Q000.datum141.exponent Elkies28.K28Q000.datum142.exponent
    Elkies28.K28Q000.datum140.root Elkies28.K28Q000.datum141.root Elkies28.K28Q000.datum142.root
    17557 17558 17559
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum140 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum140 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum140 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17557, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum141 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum141 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum141 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17558, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum142 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum142 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum142 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17559, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136579) =
      [(17557, 2), (17558, 2), (17559, 2)])

/-- Fully split scalar CSR row 136580, above 194659. -/
theorem row_136580 : ordinaryPi (FullData.A.row (136580 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 194659) := ⟨Elkies28.K28Q000.datum146.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136580 : Fin 149155) 194659
    Elkies28.K28Q000.datum146.translatedRoot Elkies28.K28Q000.datum147.translatedRoot Elkies28.K28Q000.datum148.translatedRoot
    Elkies28.K28Q000.datum146.exponent Elkies28.K28Q000.datum147.exponent Elkies28.K28Q000.datum148.exponent
    Elkies28.K28Q000.datum146.root Elkies28.K28Q000.datum147.root Elkies28.K28Q000.datum148.root
    17563 17564 17565
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum146 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum146 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum146 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17563, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum147 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum147 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum147 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17564, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum148 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum148 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum148 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17565, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136580) =
      [(17563, 2), (17564, 2), (17565, 2)])

/-- Fully split scalar CSR row 136581, above 194681. -/
theorem row_136581 : ordinaryPi (FullData.A.row (136581 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 194681) := ⟨Elkies28.K28Q000.datum150.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136581 : Fin 149155) 194681
    Elkies28.K28Q000.datum150.translatedRoot Elkies28.K28Q000.datum151.translatedRoot Elkies28.K28Q000.datum152.translatedRoot
    Elkies28.K28Q000.datum150.exponent Elkies28.K28Q000.datum151.exponent Elkies28.K28Q000.datum152.exponent
    Elkies28.K28Q000.datum150.root Elkies28.K28Q000.datum151.root Elkies28.K28Q000.datum152.root
    17567 17568 17569
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum150 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum150 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum150 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17567, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum151 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum151 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum151 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17568, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum152 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum152 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum152 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17569, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136581) =
      [(17567, 2), (17568, 2), (17569, 2)])

/-- Fully split scalar CSR row 136582, above 194723. -/
theorem row_136582 : ordinaryPi (FullData.A.row (136582 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 194723) := ⟨Elkies28.K28Q000.datum156.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136582 : Fin 149155) 194723
    Elkies28.K28Q000.datum156.translatedRoot Elkies28.K28Q000.datum157.translatedRoot Elkies28.K28Q000.datum158.translatedRoot
    Elkies28.K28Q000.datum156.exponent Elkies28.K28Q000.datum157.exponent Elkies28.K28Q000.datum158.exponent
    Elkies28.K28Q000.datum156.root Elkies28.K28Q000.datum157.root Elkies28.K28Q000.datum158.root
    17573 17574 17575
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum156 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum156 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum156 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17573, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum157 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum157 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum157 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17574, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum158 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum158 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum158 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17575, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136582) =
      [(17573, 2), (17574, 2), (17575, 2)])

/-- Fully split scalar CSR row 136583, above 194749. -/
theorem row_136583 : ordinaryPi (FullData.A.row (136583 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 194749) := ⟨Elkies28.K28Q000.datum160.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136583 : Fin 149155) 194749
    Elkies28.K28Q000.datum160.translatedRoot Elkies28.K28Q000.datum161.translatedRoot Elkies28.K28Q000.datum162.translatedRoot
    Elkies28.K28Q000.datum160.exponent Elkies28.K28Q000.datum161.exponent Elkies28.K28Q000.datum162.exponent
    Elkies28.K28Q000.datum160.root Elkies28.K28Q000.datum161.root Elkies28.K28Q000.datum162.root
    17577 17578 17579
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum160 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum160 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum160 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17577, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum161 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum161 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum161 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17578, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum162 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum162 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum162 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17579, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136583) =
      [(17577, 2), (17578, 2), (17579, 2)])

/-- Fully split scalar CSR row 136584, above 194771. -/
theorem row_136584 : ordinaryPi (FullData.A.row (136584 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 194771) := ⟨Elkies28.K28Q000.datum163.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136584 : Fin 149155) 194771
    Elkies28.K28Q000.datum163.translatedRoot Elkies28.K28Q000.datum164.translatedRoot Elkies28.K28Q000.datum165.translatedRoot
    Elkies28.K28Q000.datum163.exponent Elkies28.K28Q000.datum164.exponent Elkies28.K28Q000.datum165.exponent
    Elkies28.K28Q000.datum163.root Elkies28.K28Q000.datum164.root Elkies28.K28Q000.datum165.root
    17580 17581 17582
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum163 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum163 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum163 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17580, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum164 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum164 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum164 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17581, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum165 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum165 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum165 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17582, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136584) =
      [(17580, 2), (17581, 2), (17582, 2)])

/-- Fully split scalar CSR row 136585, above 194813. -/
theorem row_136585 : ordinaryPi (FullData.A.row (136585 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 194813) := ⟨Elkies28.K28Q000.datum166.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136585 : Fin 149155) 194813
    Elkies28.K28Q000.datum166.translatedRoot Elkies28.K28Q000.datum167.translatedRoot Elkies28.K28Q000.datum168.translatedRoot
    Elkies28.K28Q000.datum166.exponent Elkies28.K28Q000.datum167.exponent Elkies28.K28Q000.datum168.exponent
    Elkies28.K28Q000.datum166.root Elkies28.K28Q000.datum167.root Elkies28.K28Q000.datum168.root
    17583 17584 17585
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum166 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum166 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum166 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17583, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum167 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum167 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum167 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17584, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum168 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum168 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum168 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17585, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136585) =
      [(17583, 2), (17584, 2), (17585, 2)])

/-- Fully split scalar CSR row 136586, above 194819. -/
theorem row_136586 : ordinaryPi (FullData.A.row (136586 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 194819) := ⟨Elkies28.K28Q000.datum169.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136586 : Fin 149155) 194819
    Elkies28.K28Q000.datum169.translatedRoot Elkies28.K28Q000.datum170.translatedRoot Elkies28.K28Q000.datum171.translatedRoot
    Elkies28.K28Q000.datum169.exponent Elkies28.K28Q000.datum170.exponent Elkies28.K28Q000.datum171.exponent
    Elkies28.K28Q000.datum169.root Elkies28.K28Q000.datum170.root Elkies28.K28Q000.datum171.root
    17586 17587 17588
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum169 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum169 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum169 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17586, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum170 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum170 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum170 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17587, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum171 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum171 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum171 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17588, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136586) =
      [(17586, 2), (17587, 2), (17588, 2)])

/-- Fully split scalar CSR row 136587, above 194977. -/
theorem row_136587 : ordinaryPi (FullData.A.row (136587 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 194977) := ⟨Elkies28.K28Q000.datum179.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136587 : Fin 149155) 194977
    Elkies28.K28Q000.datum179.translatedRoot Elkies28.K28Q000.datum180.translatedRoot Elkies28.K28Q000.datum181.translatedRoot
    Elkies28.K28Q000.datum179.exponent Elkies28.K28Q000.datum180.exponent Elkies28.K28Q000.datum181.exponent
    Elkies28.K28Q000.datum179.root Elkies28.K28Q000.datum180.root Elkies28.K28Q000.datum181.root
    17596 17597 17598
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum179 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum179 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum179 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17596, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum180 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum180 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum180 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17597, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum181 ∈ Elkies28.K28C087.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum181 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum181 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17598, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136587) =
      [(17596, 2), (17597, 2), (17598, 2)])

/-- Fully split scalar CSR row 136588, above 195053. -/
theorem row_136588 : ordinaryPi (FullData.A.row (136588 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 195053) := ⟨Elkies28.K28Q000.datum186.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136588 : Fin 149155) 195053
    Elkies28.K28Q000.datum186.translatedRoot Elkies28.K28Q000.datum187.translatedRoot Elkies28.K28Q000.datum188.translatedRoot
    Elkies28.K28Q000.datum186.exponent Elkies28.K28Q000.datum187.exponent Elkies28.K28Q000.datum188.exponent
    Elkies28.K28Q000.datum186.root Elkies28.K28Q000.datum187.root Elkies28.K28Q000.datum188.root
    17603 17604 17605
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum186 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum186 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum186 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17603, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum187 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum187 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum187 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17604, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum188 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum188 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum188 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17605, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136588) =
      [(17603, 2), (17604, 2), (17605, 2)])

/-- Fully split scalar CSR row 136589, above 195127. -/
theorem row_136589 : ordinaryPi (FullData.A.row (136589 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 195127) := ⟨Elkies28.K28Q000.datum192.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136589 : Fin 149155) 195127
    Elkies28.K28Q000.datum192.translatedRoot Elkies28.K28Q000.datum193.translatedRoot Elkies28.K28Q000.datum194.translatedRoot
    Elkies28.K28Q000.datum192.exponent Elkies28.K28Q000.datum193.exponent Elkies28.K28Q000.datum194.exponent
    Elkies28.K28Q000.datum192.root Elkies28.K28Q000.datum193.root Elkies28.K28Q000.datum194.root
    17609 17610 17611
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum192 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum192 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum192 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17609, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum193 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum193 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum193 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17610, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum194 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum194 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum194 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17611, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136589) =
      [(17609, 2), (17610, 2), (17611, 2)])

/-- Fully split scalar CSR row 136590, above 195157. -/
theorem row_136590 : ordinaryPi (FullData.A.row (136590 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 195157) := ⟨Elkies28.K28Q000.datum195.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136590 : Fin 149155) 195157
    Elkies28.K28Q000.datum195.translatedRoot Elkies28.K28Q000.datum196.translatedRoot Elkies28.K28Q000.datum197.translatedRoot
    Elkies28.K28Q000.datum195.exponent Elkies28.K28Q000.datum196.exponent Elkies28.K28Q000.datum197.exponent
    Elkies28.K28Q000.datum195.root Elkies28.K28Q000.datum196.root Elkies28.K28Q000.datum197.root
    17612 17613 17614
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum195 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum195 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum195 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17612, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum196 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum196 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum196 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17613, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum197 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum197 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum197 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17614, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136590) =
      [(17612, 2), (17613, 2), (17614, 2)])

/-- Fully split scalar CSR row 136591, above 195203. -/
theorem row_136591 : ordinaryPi (FullData.A.row (136591 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 195203) := ⟨Elkies28.K28Q000.datum200.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136591 : Fin 149155) 195203
    Elkies28.K28Q000.datum200.translatedRoot Elkies28.K28Q000.datum201.translatedRoot Elkies28.K28Q000.datum202.translatedRoot
    Elkies28.K28Q000.datum200.exponent Elkies28.K28Q000.datum201.exponent Elkies28.K28Q000.datum202.exponent
    Elkies28.K28Q000.datum200.root Elkies28.K28Q000.datum201.root Elkies28.K28Q000.datum202.root
    17617 17618 17619
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum200 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum200 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum200 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17617, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum201 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum201 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum201 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17618, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum202 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum202 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum202 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17619, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136591) =
      [(17617, 2), (17618, 2), (17619, 2)])

/-- Fully split scalar CSR row 136592, above 195259. -/
theorem row_136592 : ordinaryPi (FullData.A.row (136592 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 195259) := ⟨Elkies28.K28Q000.datum205.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136592 : Fin 149155) 195259
    Elkies28.K28Q000.datum205.translatedRoot Elkies28.K28Q000.datum206.translatedRoot Elkies28.K28Q000.datum207.translatedRoot
    Elkies28.K28Q000.datum205.exponent Elkies28.K28Q000.datum206.exponent Elkies28.K28Q000.datum207.exponent
    Elkies28.K28Q000.datum205.root Elkies28.K28Q000.datum206.root Elkies28.K28Q000.datum207.root
    17622 17623 17624
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum205 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum205 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum205 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17622, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum206 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum206 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum206 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17623, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum207 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum207 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum207 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17624, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136592) =
      [(17622, 2), (17623, 2), (17624, 2)])

/-- Fully split scalar CSR row 136593, above 195389. -/
theorem row_136593 : ordinaryPi (FullData.A.row (136593 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 195389) := ⟨Elkies28.K28Q000.datum214.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136593 : Fin 149155) 195389
    Elkies28.K28Q000.datum214.translatedRoot Elkies28.K28Q000.datum215.translatedRoot Elkies28.K28Q000.datum216.translatedRoot
    Elkies28.K28Q000.datum214.exponent Elkies28.K28Q000.datum215.exponent Elkies28.K28Q000.datum216.exponent
    Elkies28.K28Q000.datum214.root Elkies28.K28Q000.datum215.root Elkies28.K28Q000.datum216.root
    17631 17632 17633
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum214 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum214 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum214 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17631, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum215 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum215 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum215 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17632, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum216 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum216 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum216 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17633, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136593) =
      [(17631, 2), (17632, 2), (17633, 2)])

/-- Fully split scalar CSR row 136594, above 195413. -/
theorem row_136594 : ordinaryPi (FullData.A.row (136594 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 195413) := ⟨Elkies28.K28Q000.datum218.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136594 : Fin 149155) 195413
    Elkies28.K28Q000.datum218.translatedRoot Elkies28.K28Q000.datum219.translatedRoot Elkies28.K28Q000.datum220.translatedRoot
    Elkies28.K28Q000.datum218.exponent Elkies28.K28Q000.datum219.exponent Elkies28.K28Q000.datum220.exponent
    Elkies28.K28Q000.datum218.root Elkies28.K28Q000.datum219.root Elkies28.K28Q000.datum220.root
    17635 17636 17637
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum218 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum218 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum218 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17635, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum219 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum219 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum219 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17636, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum220 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum220 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum220 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17637, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136594) =
      [(17635, 2), (17636, 2), (17637, 2)])

/-- Fully split scalar CSR row 136595, above 195457. -/
theorem row_136595 : ordinaryPi (FullData.A.row (136595 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 195457) := ⟨Elkies28.K28Q000.datum222.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136595 : Fin 149155) 195457
    Elkies28.K28Q000.datum222.translatedRoot Elkies28.K28Q000.datum223.translatedRoot Elkies28.K28Q000.datum224.translatedRoot
    Elkies28.K28Q000.datum222.exponent Elkies28.K28Q000.datum223.exponent Elkies28.K28Q000.datum224.exponent
    Elkies28.K28Q000.datum222.root Elkies28.K28Q000.datum223.root Elkies28.K28Q000.datum224.root
    17639 17640 17641
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum222 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum222 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum222 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17639, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum223 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum223 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum223 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17640, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum224 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum224 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum224 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17641, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136595) =
      [(17639, 2), (17640, 2), (17641, 2)])

/-- Fully split scalar CSR row 136596, above 195539. -/
theorem row_136596 : ordinaryPi (FullData.A.row (136596 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 195539) := ⟨Elkies28.K28Q000.datum227.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136596 : Fin 149155) 195539
    Elkies28.K28Q000.datum227.translatedRoot Elkies28.K28Q000.datum228.translatedRoot Elkies28.K28Q000.datum229.translatedRoot
    Elkies28.K28Q000.datum227.exponent Elkies28.K28Q000.datum228.exponent Elkies28.K28Q000.datum229.exponent
    Elkies28.K28Q000.datum227.root Elkies28.K28Q000.datum228.root Elkies28.K28Q000.datum229.root
    17644 17645 17646
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum227 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum227 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum227 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17644, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum228 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum228 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum228 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17645, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum229 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum229 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum229 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17646, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136596) =
      [(17644, 2), (17645, 2), (17646, 2)])

/-- Fully split scalar CSR row 136597, above 195541. -/
theorem row_136597 : ordinaryPi (FullData.A.row (136597 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 195541) := ⟨Elkies28.K28Q000.datum230.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136597 : Fin 149155) 195541
    Elkies28.K28Q000.datum230.translatedRoot Elkies28.K28Q000.datum231.translatedRoot Elkies28.K28Q000.datum232.translatedRoot
    Elkies28.K28Q000.datum230.exponent Elkies28.K28Q000.datum231.exponent Elkies28.K28Q000.datum232.exponent
    Elkies28.K28Q000.datum230.root Elkies28.K28Q000.datum231.root Elkies28.K28Q000.datum232.root
    17647 17648 17649
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum230 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum230 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum230 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17647, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum231 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum231 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum231 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17648, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum232 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum232 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum232 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17649, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136597) =
      [(17647, 2), (17648, 2), (17649, 2)])

/-- Fully split scalar CSR row 136598, above 195659. -/
theorem row_136598 : ordinaryPi (FullData.A.row (136598 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 195659) := ⟨Elkies28.K28Q000.datum235.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136598 : Fin 149155) 195659
    Elkies28.K28Q000.datum235.translatedRoot Elkies28.K28Q000.datum236.translatedRoot Elkies28.K28Q000.datum237.translatedRoot
    Elkies28.K28Q000.datum235.exponent Elkies28.K28Q000.datum236.exponent Elkies28.K28Q000.datum237.exponent
    Elkies28.K28Q000.datum235.root Elkies28.K28Q000.datum236.root Elkies28.K28Q000.datum237.root
    17652 17653 17654
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum235 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum235 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum235 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17652, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum236 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum236 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum236 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17653, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum237 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum237 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum237 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17654, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136598) =
      [(17652, 2), (17653, 2), (17654, 2)])

/-- Fully split scalar CSR row 136599, above 195787. -/
theorem row_136599 : ordinaryPi (FullData.A.row (136599 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 195787) := ⟨Elkies28.K28Q000.datum247.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136599 : Fin 149155) 195787
    Elkies28.K28Q000.datum247.translatedRoot Elkies28.K28Q000.datum248.translatedRoot Elkies28.K28Q000.datum249.translatedRoot
    Elkies28.K28Q000.datum247.exponent Elkies28.K28Q000.datum248.exponent Elkies28.K28Q000.datum249.exponent
    Elkies28.K28Q000.datum247.root Elkies28.K28Q000.datum248.root Elkies28.K28Q000.datum249.root
    17664 17665 17666
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum247 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum247 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum247 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17664, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum248 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum248 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum248 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17665, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum249 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum249 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum249 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17666, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136599) =
      [(17664, 2), (17665, 2), (17666, 2)])

/-- Fully split scalar CSR row 136600, above 195791. -/
theorem row_136600 : ordinaryPi (FullData.A.row (136600 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 195791) := ⟨Elkies28.K28Q000.datum250.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136600 : Fin 149155) 195791
    Elkies28.K28Q000.datum250.translatedRoot Elkies28.K28Q000.datum251.translatedRoot Elkies28.K28Q000.datum252.translatedRoot
    Elkies28.K28Q000.datum250.exponent Elkies28.K28Q000.datum251.exponent Elkies28.K28Q000.datum252.exponent
    Elkies28.K28Q000.datum250.root Elkies28.K28Q000.datum251.root Elkies28.K28Q000.datum252.root
    17667 17668 17669
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum250 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum250 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum250 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17667, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum251 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum251 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum251 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17668, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum252 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum252 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum252 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17669, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136600) =
      [(17667, 2), (17668, 2), (17669, 2)])

/-- Fully split scalar CSR row 136601, above 195977. -/
theorem row_136601 : ordinaryPi (FullData.A.row (136601 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 195977) := ⟨Elkies28.K28Q000.datum263.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136601 : Fin 149155) 195977
    Elkies28.K28Q000.datum263.translatedRoot Elkies28.K28Q000.datum264.translatedRoot Elkies28.K28Q000.datum265.translatedRoot
    Elkies28.K28Q000.datum263.exponent Elkies28.K28Q000.datum264.exponent Elkies28.K28Q000.datum265.exponent
    Elkies28.K28Q000.datum263.root Elkies28.K28Q000.datum264.root Elkies28.K28Q000.datum265.root
    17680 17681 17682
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum263 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum263 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum263 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17680, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum264 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum264 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum264 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17681, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum265 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum265 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum265 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17682, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136601) =
      [(17680, 2), (17681, 2), (17682, 2)])

/-- Fully split scalar CSR row 136602, above 195991. -/
theorem row_136602 : ordinaryPi (FullData.A.row (136602 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 195991) := ⟨Elkies28.K28Q000.datum266.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136602 : Fin 149155) 195991
    Elkies28.K28Q000.datum266.translatedRoot Elkies28.K28Q000.datum267.translatedRoot Elkies28.K28Q000.datum268.translatedRoot
    Elkies28.K28Q000.datum266.exponent Elkies28.K28Q000.datum267.exponent Elkies28.K28Q000.datum268.exponent
    Elkies28.K28Q000.datum266.root Elkies28.K28Q000.datum267.root Elkies28.K28Q000.datum268.root
    17683 17684 17685
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum266 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum266 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum266 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17683, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum267 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum267 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum267 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17684, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum268 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum268 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum268 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17685, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136602) =
      [(17683, 2), (17684, 2), (17685, 2)])

/-- Fully split scalar CSR row 136603, above 195997. -/
theorem row_136603 : ordinaryPi (FullData.A.row (136603 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 195997) := ⟨Elkies28.K28Q000.datum269.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136603 : Fin 149155) 195997
    Elkies28.K28Q000.datum269.translatedRoot Elkies28.K28Q000.datum270.translatedRoot Elkies28.K28Q000.datum271.translatedRoot
    Elkies28.K28Q000.datum269.exponent Elkies28.K28Q000.datum270.exponent Elkies28.K28Q000.datum271.exponent
    Elkies28.K28Q000.datum269.root Elkies28.K28Q000.datum270.root Elkies28.K28Q000.datum271.root
    17686 17687 17688
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum269 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum269 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum269 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17686, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum270 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum270 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum270 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17687, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum271 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum271 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum271 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17688, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136603) =
      [(17686, 2), (17687, 2), (17688, 2)])

/-- Fully split scalar CSR row 136604, above 196039. -/
theorem row_136604 : ordinaryPi (FullData.A.row (136604 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 196039) := ⟨Elkies28.K28Q000.datum272.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136604 : Fin 149155) 196039
    Elkies28.K28Q000.datum272.translatedRoot Elkies28.K28Q000.datum273.translatedRoot Elkies28.K28Q000.datum274.translatedRoot
    Elkies28.K28Q000.datum272.exponent Elkies28.K28Q000.datum273.exponent Elkies28.K28Q000.datum274.exponent
    Elkies28.K28Q000.datum272.root Elkies28.K28Q000.datum273.root Elkies28.K28Q000.datum274.root
    17689 17690 17691
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum272 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum272 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum272 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17689, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum273 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum273 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum273 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17690, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum274 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum274 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum274 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17691, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136604) =
      [(17689, 2), (17690, 2), (17691, 2)])

/-- Fully split scalar CSR row 136605, above 196043. -/
theorem row_136605 : ordinaryPi (FullData.A.row (136605 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 196043) := ⟨Elkies28.K28Q000.datum275.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136605 : Fin 149155) 196043
    Elkies28.K28Q000.datum275.translatedRoot Elkies28.K28Q000.datum276.translatedRoot Elkies28.K28Q000.datum277.translatedRoot
    Elkies28.K28Q000.datum275.exponent Elkies28.K28Q000.datum276.exponent Elkies28.K28Q000.datum277.exponent
    Elkies28.K28Q000.datum275.root Elkies28.K28Q000.datum276.root Elkies28.K28Q000.datum277.root
    17692 17693 17694
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum275 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum275 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum275 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17692, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum276 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum276 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum276 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17693, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum277 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum277 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum277 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17694, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136605) =
      [(17692, 2), (17693, 2), (17694, 2)])

/-- Fully split scalar CSR row 136606, above 196159. -/
theorem row_136606 : ordinaryPi (FullData.A.row (136606 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 196159) := ⟨Elkies28.K28Q000.datum281.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136606 : Fin 149155) 196159
    Elkies28.K28Q000.datum281.translatedRoot Elkies28.K28Q000.datum282.translatedRoot Elkies28.K28Q000.datum283.translatedRoot
    Elkies28.K28Q000.datum281.exponent Elkies28.K28Q000.datum282.exponent Elkies28.K28Q000.datum283.exponent
    Elkies28.K28Q000.datum281.root Elkies28.K28Q000.datum282.root Elkies28.K28Q000.datum283.root
    17698 17699 17700
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum281 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum281 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum281 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17698, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum282 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum282 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum282 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17699, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum283 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum283 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum283 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17700, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136606) =
      [(17698, 2), (17699, 2), (17700, 2)])

/-- Fully split scalar CSR row 136607, above 196181. -/
theorem row_136607 : ordinaryPi (FullData.A.row (136607 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 196181) := ⟨Elkies28.K28Q000.datum286.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136607 : Fin 149155) 196181
    Elkies28.K28Q000.datum286.translatedRoot Elkies28.K28Q000.datum287.translatedRoot Elkies28.K28Q000.datum288.translatedRoot
    Elkies28.K28Q000.datum286.exponent Elkies28.K28Q000.datum287.exponent Elkies28.K28Q000.datum288.exponent
    Elkies28.K28Q000.datum286.root Elkies28.K28Q000.datum287.root Elkies28.K28Q000.datum288.root
    17703 17704 17705
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum286 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum286 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum286 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17703, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum287 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum287 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum287 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17704, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum288 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum288 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum288 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17705, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136607) =
      [(17703, 2), (17704, 2), (17705, 2)])

/-- Fully split scalar CSR row 136608, above 196277. -/
theorem row_136608 : ordinaryPi (FullData.A.row (136608 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 196277) := ⟨Elkies28.K28Q000.datum290.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136608 : Fin 149155) 196277
    Elkies28.K28Q000.datum290.translatedRoot Elkies28.K28Q000.datum291.translatedRoot Elkies28.K28Q000.datum292.translatedRoot
    Elkies28.K28Q000.datum290.exponent Elkies28.K28Q000.datum291.exponent Elkies28.K28Q000.datum292.exponent
    Elkies28.K28Q000.datum290.root Elkies28.K28Q000.datum291.root Elkies28.K28Q000.datum292.root
    17707 17708 17709
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum290 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum290 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum290 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17707, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum291 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum291 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum291 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17708, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum292 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum292 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum292 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17709, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136608) =
      [(17707, 2), (17708, 2), (17709, 2)])

/-- Fully split scalar CSR row 136609, above 196459. -/
theorem row_136609 : ordinaryPi (FullData.A.row (136609 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 196459) := ⟨Elkies28.K28Q000.datum298.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136609 : Fin 149155) 196459
    Elkies28.K28Q000.datum298.translatedRoot Elkies28.K28Q000.datum299.translatedRoot Elkies28.K28Q000.datum300.translatedRoot
    Elkies28.K28Q000.datum298.exponent Elkies28.K28Q000.datum299.exponent Elkies28.K28Q000.datum300.exponent
    Elkies28.K28Q000.datum298.root Elkies28.K28Q000.datum299.root Elkies28.K28Q000.datum300.root
    17715 17716 17717
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum298 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum298 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum298 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17715, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum299 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum299 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum299 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum300 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum300 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum300 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17717, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136609) =
      [(17715, 2), (17716, 2), (17717, 2)])

/-- Fully split scalar CSR row 136610, above 196499. -/
theorem row_136610 : ordinaryPi (FullData.A.row (136610 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 196499) := ⟨Elkies28.K28Q000.datum301.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136610 : Fin 149155) 196499
    Elkies28.K28Q000.datum301.translatedRoot Elkies28.K28Q000.datum302.translatedRoot Elkies28.K28Q000.datum303.translatedRoot
    Elkies28.K28Q000.datum301.exponent Elkies28.K28Q000.datum302.exponent Elkies28.K28Q000.datum303.exponent
    Elkies28.K28Q000.datum301.root Elkies28.K28Q000.datum302.root Elkies28.K28Q000.datum303.root
    17718 17719 17720
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum301 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum301 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum301 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17718, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum302 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum302 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum302 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17719, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum303 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum303 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum303 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17720, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136610) =
      [(17718, 2), (17719, 2), (17720, 2)])

/-- Fully split scalar CSR row 136611, above 196519. -/
theorem row_136611 : ordinaryPi (FullData.A.row (136611 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 196519) := ⟨Elkies28.K28Q000.datum305.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136611 : Fin 149155) 196519
    Elkies28.K28Q000.datum305.translatedRoot Elkies28.K28Q000.datum306.translatedRoot Elkies28.K28Q000.datum307.translatedRoot
    Elkies28.K28Q000.datum305.exponent Elkies28.K28Q000.datum306.exponent Elkies28.K28Q000.datum307.exponent
    Elkies28.K28Q000.datum305.root Elkies28.K28Q000.datum306.root Elkies28.K28Q000.datum307.root
    17722 17723 17724
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum305 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum305 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum305 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17722, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum306 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum306 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum306 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17723, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum307 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum307 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum307 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17724, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136611) =
      [(17722, 2), (17723, 2), (17724, 2)])

/-- Fully split scalar CSR row 136612, above 196583. -/
theorem row_136612 : ordinaryPi (FullData.A.row (136612 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 196583) := ⟨Elkies28.K28Q000.datum312.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136612 : Fin 149155) 196583
    Elkies28.K28Q000.datum312.translatedRoot Elkies28.K28Q000.datum313.translatedRoot Elkies28.K28Q000.datum314.translatedRoot
    Elkies28.K28Q000.datum312.exponent Elkies28.K28Q000.datum313.exponent Elkies28.K28Q000.datum314.exponent
    Elkies28.K28Q000.datum312.root Elkies28.K28Q000.datum313.root Elkies28.K28Q000.datum314.root
    17729 17730 17731
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum312 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum312 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum312 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17729, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum313 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum313 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum313 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17730, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum314 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum314 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum314 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17731, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136612) =
      [(17729, 2), (17730, 2), (17731, 2)])

/-- Fully split scalar CSR row 136613, above 196817. -/
theorem row_136613 : ordinaryPi (FullData.A.row (136613 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 196817) := ⟨Elkies28.K28Q000.datum325.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136613 : Fin 149155) 196817
    Elkies28.K28Q000.datum325.translatedRoot Elkies28.K28Q000.datum326.translatedRoot Elkies28.K28Q000.datum327.translatedRoot
    Elkies28.K28Q000.datum325.exponent Elkies28.K28Q000.datum326.exponent Elkies28.K28Q000.datum327.exponent
    Elkies28.K28Q000.datum325.root Elkies28.K28Q000.datum326.root Elkies28.K28Q000.datum327.root
    17742 17743 17744
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum325 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum325 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum325 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17742, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum326 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum326 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum326 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17743, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum327 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum327 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum327 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17744, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136613) =
      [(17742, 2), (17743, 2), (17744, 2)])

/-- Fully split scalar CSR row 136614, above 196871. -/
theorem row_136614 : ordinaryPi (FullData.A.row (136614 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 196871) := ⟨Elkies28.K28Q000.datum329.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136614 : Fin 149155) 196871
    Elkies28.K28Q000.datum329.translatedRoot Elkies28.K28Q000.datum330.translatedRoot Elkies28.K28Q000.datum331.translatedRoot
    Elkies28.K28Q000.datum329.exponent Elkies28.K28Q000.datum330.exponent Elkies28.K28Q000.datum331.exponent
    Elkies28.K28Q000.datum329.root Elkies28.K28Q000.datum330.root Elkies28.K28Q000.datum331.root
    17746 17747 17748
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum329 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum329 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum329 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17746, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum330 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum330 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum330 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17747, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum331 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum331 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum331 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17748, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136614) =
      [(17746, 2), (17747, 2), (17748, 2)])

/-- Fully split scalar CSR row 136615, above 196873. -/
theorem row_136615 : ordinaryPi (FullData.A.row (136615 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 196873) := ⟨Elkies28.K28Q000.datum332.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136615 : Fin 149155) 196873
    Elkies28.K28Q000.datum332.translatedRoot Elkies28.K28Q000.datum333.translatedRoot Elkies28.K28Q000.datum334.translatedRoot
    Elkies28.K28Q000.datum332.exponent Elkies28.K28Q000.datum333.exponent Elkies28.K28Q000.datum334.exponent
    Elkies28.K28Q000.datum332.root Elkies28.K28Q000.datum333.root Elkies28.K28Q000.datum334.root
    17749 17750 17751
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum332 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum332 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum332 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17749, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum333 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum333 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum333 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17750, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum334 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum334 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum334 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17751, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136615) =
      [(17749, 2), (17750, 2), (17751, 2)])

/-- Fully split scalar CSR row 136616, above 196901. -/
theorem row_136616 : ordinaryPi (FullData.A.row (136616 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 196901) := ⟨Elkies28.K28Q000.datum335.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136616 : Fin 149155) 196901
    Elkies28.K28Q000.datum335.translatedRoot Elkies28.K28Q000.datum336.translatedRoot Elkies28.K28Q000.datum337.translatedRoot
    Elkies28.K28Q000.datum335.exponent Elkies28.K28Q000.datum336.exponent Elkies28.K28Q000.datum337.exponent
    Elkies28.K28Q000.datum335.root Elkies28.K28Q000.datum336.root Elkies28.K28Q000.datum337.root
    17752 17753 17754
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum335 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum335 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum335 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17752, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum336 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum336 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum336 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17753, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum337 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum337 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum337 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17754, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136616) =
      [(17752, 2), (17753, 2), (17754, 2)])

/-- Fully split scalar CSR row 136617, above 196919. -/
theorem row_136617 : ordinaryPi (FullData.A.row (136617 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 196919) := ⟨Elkies28.K28Q000.datum339.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136617 : Fin 149155) 196919
    Elkies28.K28Q000.datum339.translatedRoot Elkies28.K28Q000.datum340.translatedRoot Elkies28.K28Q000.datum341.translatedRoot
    Elkies28.K28Q000.datum339.exponent Elkies28.K28Q000.datum340.exponent Elkies28.K28Q000.datum341.exponent
    Elkies28.K28Q000.datum339.root Elkies28.K28Q000.datum340.root Elkies28.K28Q000.datum341.root
    17756 17757 17758
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum339 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum339 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum339 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17756, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum340 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum340 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum340 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17757, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum341 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum341 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum341 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17758, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136617) =
      [(17756, 2), (17757, 2), (17758, 2)])

/-- Fully split scalar CSR row 136618, above 196991. -/
theorem row_136618 : ordinaryPi (FullData.A.row (136618 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 196991) := ⟨Elkies28.K28Q000.datum342.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136618 : Fin 149155) 196991
    Elkies28.K28Q000.datum342.translatedRoot Elkies28.K28Q000.datum343.translatedRoot Elkies28.K28Q000.datum344.translatedRoot
    Elkies28.K28Q000.datum342.exponent Elkies28.K28Q000.datum343.exponent Elkies28.K28Q000.datum344.exponent
    Elkies28.K28Q000.datum342.root Elkies28.K28Q000.datum343.root Elkies28.K28Q000.datum344.root
    17759 17760 17761
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum342 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum342 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum342 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17759, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum343 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum343 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum343 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17760, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum344 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum344 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum344 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17761, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136618) =
      [(17759, 2), (17760, 2), (17761, 2)])

/-- Fully split scalar CSR row 136619, above 197023. -/
theorem row_136619 : ordinaryPi (FullData.A.row (136619 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 197023) := ⟨Elkies28.K28Q000.datum348.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136619 : Fin 149155) 197023
    Elkies28.K28Q000.datum348.translatedRoot Elkies28.K28Q000.datum349.translatedRoot Elkies28.K28Q000.datum350.translatedRoot
    Elkies28.K28Q000.datum348.exponent Elkies28.K28Q000.datum349.exponent Elkies28.K28Q000.datum350.exponent
    Elkies28.K28Q000.datum348.root Elkies28.K28Q000.datum349.root Elkies28.K28Q000.datum350.root
    17765 17766 17767
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum348 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum348 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum348 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17765, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum349 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum349 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum349 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17766, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum350 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum350 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum350 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17767, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136619) =
      [(17765, 2), (17766, 2), (17767, 2)])

/-- Fully split scalar CSR row 136620, above 197033. -/
theorem row_136620 : ordinaryPi (FullData.A.row (136620 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 197033) := ⟨Elkies28.K28Q000.datum351.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136620 : Fin 149155) 197033
    Elkies28.K28Q000.datum351.translatedRoot Elkies28.K28Q000.datum352.translatedRoot Elkies28.K28Q000.datum353.translatedRoot
    Elkies28.K28Q000.datum351.exponent Elkies28.K28Q000.datum352.exponent Elkies28.K28Q000.datum353.exponent
    Elkies28.K28Q000.datum351.root Elkies28.K28Q000.datum352.root Elkies28.K28Q000.datum353.root
    17768 17769 17770
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum351 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum351 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum351 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17768, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum352 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum352 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum352 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17769, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum353 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum353 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum353 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17770, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136620) =
      [(17768, 2), (17769, 2), (17770, 2)])

/-- Fully split scalar CSR row 136621, above 197243. -/
theorem row_136621 : ordinaryPi (FullData.A.row (136621 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 197243) := ⟨Elkies28.K28Q000.datum364.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136621 : Fin 149155) 197243
    Elkies28.K28Q000.datum364.translatedRoot Elkies28.K28Q000.datum365.translatedRoot Elkies28.K28Q000.datum366.translatedRoot
    Elkies28.K28Q000.datum364.exponent Elkies28.K28Q000.datum365.exponent Elkies28.K28Q000.datum366.exponent
    Elkies28.K28Q000.datum364.root Elkies28.K28Q000.datum365.root Elkies28.K28Q000.datum366.root
    17781 17782 17783
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum364 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum364 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum364 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17781, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum365 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum365 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum365 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17782, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum366 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum366 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum366 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17783, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136621) =
      [(17781, 2), (17782, 2), (17783, 2)])

/-- Fully split scalar CSR row 136622, above 197261. -/
theorem row_136622 : ordinaryPi (FullData.A.row (136622 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 197261) := ⟨Elkies28.K28Q000.datum368.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136622 : Fin 149155) 197261
    Elkies28.K28Q000.datum368.translatedRoot Elkies28.K28Q000.datum369.translatedRoot Elkies28.K28Q000.datum370.translatedRoot
    Elkies28.K28Q000.datum368.exponent Elkies28.K28Q000.datum369.exponent Elkies28.K28Q000.datum370.exponent
    Elkies28.K28Q000.datum368.root Elkies28.K28Q000.datum369.root Elkies28.K28Q000.datum370.root
    17785 17786 17787
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum368 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum368 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum368 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17785, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum369 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum369 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum369 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17786, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum370 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum370 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum370 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17787, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136622) =
      [(17785, 2), (17786, 2), (17787, 2)])

/-- Fully split scalar CSR row 136623, above 197279. -/
theorem row_136623 : ordinaryPi (FullData.A.row (136623 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 197279) := ⟨Elkies28.K28Q000.datum371.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136623 : Fin 149155) 197279
    Elkies28.K28Q000.datum371.translatedRoot Elkies28.K28Q000.datum372.translatedRoot Elkies28.K28Q000.datum373.translatedRoot
    Elkies28.K28Q000.datum371.exponent Elkies28.K28Q000.datum372.exponent Elkies28.K28Q000.datum373.exponent
    Elkies28.K28Q000.datum371.root Elkies28.K28Q000.datum372.root Elkies28.K28Q000.datum373.root
    17788 17789 17790
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum371 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum371 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum371 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17788, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum372 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum372 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum372 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17789, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum373 ∈ Elkies28.K28C088.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum373 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum373 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17790, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136623) =
      [(17788, 2), (17789, 2), (17790, 2)])

/-- Fully split scalar CSR row 136624, above 197567. -/
theorem row_136624 : ordinaryPi (FullData.A.row (136624 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 197567) := ⟨Elkies28.K28Q000.datum388.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136624 : Fin 149155) 197567
    Elkies28.K28Q000.datum388.translatedRoot Elkies28.K28Q000.datum389.translatedRoot Elkies28.K28Q000.datum390.translatedRoot
    Elkies28.K28Q000.datum388.exponent Elkies28.K28Q000.datum389.exponent Elkies28.K28Q000.datum390.exponent
    Elkies28.K28Q000.datum388.root Elkies28.K28Q000.datum389.root Elkies28.K28Q000.datum390.root
    17805 17806 17807
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum388 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum388 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum388 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17805, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum389 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum389 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum389 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17806, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum390 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum390 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum390 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17807, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136624) =
      [(17805, 2), (17806, 2), (17807, 2)])

/-- Fully split scalar CSR row 136625, above 197609. -/
theorem row_136625 : ordinaryPi (FullData.A.row (136625 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 197609) := ⟨Elkies28.K28Q000.datum394.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136625 : Fin 149155) 197609
    Elkies28.K28Q000.datum394.translatedRoot Elkies28.K28Q000.datum395.translatedRoot Elkies28.K28Q000.datum396.translatedRoot
    Elkies28.K28Q000.datum394.exponent Elkies28.K28Q000.datum395.exponent Elkies28.K28Q000.datum396.exponent
    Elkies28.K28Q000.datum394.root Elkies28.K28Q000.datum395.root Elkies28.K28Q000.datum396.root
    17811 17812 17813
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum394 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum394 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum394 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17811, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum395 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum395 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum395 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17812, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum396 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum396 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum396 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17813, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136625) =
      [(17811, 2), (17812, 2), (17813, 2)])

/-- Fully split scalar CSR row 136626, above 197699. -/
theorem row_136626 : ordinaryPi (FullData.A.row (136626 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 197699) := ⟨Elkies28.K28Q001.datum000.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136626 : Fin 149155) 197699
    Elkies28.K28Q001.datum000.translatedRoot Elkies28.K28Q001.datum001.translatedRoot Elkies28.K28Q001.datum002.translatedRoot
    Elkies28.K28Q001.datum000.exponent Elkies28.K28Q001.datum001.exponent Elkies28.K28Q001.datum002.exponent
    Elkies28.K28Q001.datum000.root Elkies28.K28Q001.datum001.root Elkies28.K28Q001.datum002.root
    17817 17818 17819
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum000 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum000 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum000 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17817, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum001 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum001 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum001 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17818, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum002 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum002 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum002 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17819, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136626) =
      [(17817, 2), (17818, 2), (17819, 2)])

/-- Fully split scalar CSR row 136627, above 197711. -/
theorem row_136627 : ordinaryPi (FullData.A.row (136627 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 197711) := ⟨Elkies28.K28Q001.datum003.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136627 : Fin 149155) 197711
    Elkies28.K28Q001.datum003.translatedRoot Elkies28.K28Q001.datum004.translatedRoot Elkies28.K28Q001.datum005.translatedRoot
    Elkies28.K28Q001.datum003.exponent Elkies28.K28Q001.datum004.exponent Elkies28.K28Q001.datum005.exponent
    Elkies28.K28Q001.datum003.root Elkies28.K28Q001.datum004.root Elkies28.K28Q001.datum005.root
    17820 17821 17822
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum003 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum003 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum003 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17820, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum004 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum004 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum004 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17821, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum005 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum005 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum005 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17822, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136627) =
      [(17820, 2), (17821, 2), (17822, 2)])

/-- Fully split scalar CSR row 136628, above 197759. -/
theorem row_136628 : ordinaryPi (FullData.A.row (136628 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 197759) := ⟨Elkies28.K28Q001.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136628 : Fin 149155) 197759
    Elkies28.K28Q001.datum009.translatedRoot Elkies28.K28Q001.datum010.translatedRoot Elkies28.K28Q001.datum011.translatedRoot
    Elkies28.K28Q001.datum009.exponent Elkies28.K28Q001.datum010.exponent Elkies28.K28Q001.datum011.exponent
    Elkies28.K28Q001.datum009.root Elkies28.K28Q001.datum010.root Elkies28.K28Q001.datum011.root
    17826 17827 17828
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum009 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum009 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum009 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17826, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum010 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum010 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum010 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17827, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum011 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum011 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum011 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17828, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136628) =
      [(17826, 2), (17827, 2), (17828, 2)])

/-- Fully split scalar CSR row 136629, above 197959. -/
theorem row_136629 : ordinaryPi (FullData.A.row (136629 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 197959) := ⟨Elkies28.K28Q001.datum022.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136629 : Fin 149155) 197959
    Elkies28.K28Q001.datum022.translatedRoot Elkies28.K28Q001.datum023.translatedRoot Elkies28.K28Q001.datum024.translatedRoot
    Elkies28.K28Q001.datum022.exponent Elkies28.K28Q001.datum023.exponent Elkies28.K28Q001.datum024.exponent
    Elkies28.K28Q001.datum022.root Elkies28.K28Q001.datum023.root Elkies28.K28Q001.datum024.root
    17839 17840 17841
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum022 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum022 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum022 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17839, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum023 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum023 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum023 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17840, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum024 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum024 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum024 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17841, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136629) =
      [(17839, 2), (17840, 2), (17841, 2)])

/-- Fully split scalar CSR row 136630, above 198013. -/
theorem row_136630 : ordinaryPi (FullData.A.row (136630 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 198013) := ⟨Elkies28.K28Q001.datum025.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136630 : Fin 149155) 198013
    Elkies28.K28Q001.datum025.translatedRoot Elkies28.K28Q001.datum026.translatedRoot Elkies28.K28Q001.datum027.translatedRoot
    Elkies28.K28Q001.datum025.exponent Elkies28.K28Q001.datum026.exponent Elkies28.K28Q001.datum027.exponent
    Elkies28.K28Q001.datum025.root Elkies28.K28Q001.datum026.root Elkies28.K28Q001.datum027.root
    17842 17843 17844
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum025 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum025 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum025 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17842, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum026 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum026 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum026 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17843, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum027 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum027 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum027 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17844, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136630) =
      [(17842, 2), (17843, 2), (17844, 2)])

/-- Fully split scalar CSR row 136631, above 198017. -/
theorem row_136631 : ordinaryPi (FullData.A.row (136631 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 198017) := ⟨Elkies28.K28Q001.datum028.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136631 : Fin 149155) 198017
    Elkies28.K28Q001.datum028.translatedRoot Elkies28.K28Q001.datum029.translatedRoot Elkies28.K28Q001.datum030.translatedRoot
    Elkies28.K28Q001.datum028.exponent Elkies28.K28Q001.datum029.exponent Elkies28.K28Q001.datum030.exponent
    Elkies28.K28Q001.datum028.root Elkies28.K28Q001.datum029.root Elkies28.K28Q001.datum030.root
    17845 17846 17847
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum028 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum028 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum028 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17845, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum029 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum029 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum029 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17846, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum030 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum030 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum030 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17847, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136631) =
      [(17845, 2), (17846, 2), (17847, 2)])

/-- Fully split scalar CSR row 136632, above 198043. -/
theorem row_136632 : ordinaryPi (FullData.A.row (136632 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 198043) := ⟨Elkies28.K28Q001.datum032.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136632 : Fin 149155) 198043
    Elkies28.K28Q001.datum032.translatedRoot Elkies28.K28Q001.datum033.translatedRoot Elkies28.K28Q001.datum034.translatedRoot
    Elkies28.K28Q001.datum032.exponent Elkies28.K28Q001.datum033.exponent Elkies28.K28Q001.datum034.exponent
    Elkies28.K28Q001.datum032.root Elkies28.K28Q001.datum033.root Elkies28.K28Q001.datum034.root
    17849 17850 17851
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum032 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum032 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum032 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum033 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum033 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum033 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17850, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum034 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum034 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum034 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17851, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136632) =
      [(17849, 2), (17850, 2), (17851, 2)])

/-- Fully split scalar CSR row 136633, above 198259. -/
theorem row_136633 : ordinaryPi (FullData.A.row (136633 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 198259) := ⟨Elkies28.K28Q001.datum049.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136633 : Fin 149155) 198259
    Elkies28.K28Q001.datum049.translatedRoot Elkies28.K28Q001.datum050.translatedRoot Elkies28.K28Q001.datum051.translatedRoot
    Elkies28.K28Q001.datum049.exponent Elkies28.K28Q001.datum050.exponent Elkies28.K28Q001.datum051.exponent
    Elkies28.K28Q001.datum049.root Elkies28.K28Q001.datum050.root Elkies28.K28Q001.datum051.root
    17866 17867 17868
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum049 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum049 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum049 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17866, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum050 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum050 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum050 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17867, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum051 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum051 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum051 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17868, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136633) =
      [(17866, 2), (17867, 2), (17868, 2)])

/-- Fully split scalar CSR row 136634, above 198277. -/
theorem row_136634 : ordinaryPi (FullData.A.row (136634 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 198277) := ⟨Elkies28.K28Q001.datum052.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136634 : Fin 149155) 198277
    Elkies28.K28Q001.datum052.translatedRoot Elkies28.K28Q001.datum053.translatedRoot Elkies28.K28Q001.datum054.translatedRoot
    Elkies28.K28Q001.datum052.exponent Elkies28.K28Q001.datum053.exponent Elkies28.K28Q001.datum054.exponent
    Elkies28.K28Q001.datum052.root Elkies28.K28Q001.datum053.root Elkies28.K28Q001.datum054.root
    17869 17870 17871
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum052 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum052 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum052 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17869, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum053 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum053 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum053 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17870, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum054 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum054 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum054 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17871, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136634) =
      [(17869, 2), (17870, 2), (17871, 2)])

/-- Fully split scalar CSR row 136635, above 198313. -/
theorem row_136635 : ordinaryPi (FullData.A.row (136635 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 198313) := ⟨Elkies28.K28Q001.datum057.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136635 : Fin 149155) 198313
    Elkies28.K28Q001.datum057.translatedRoot Elkies28.K28Q001.datum058.translatedRoot Elkies28.K28Q001.datum059.translatedRoot
    Elkies28.K28Q001.datum057.exponent Elkies28.K28Q001.datum058.exponent Elkies28.K28Q001.datum059.exponent
    Elkies28.K28Q001.datum057.root Elkies28.K28Q001.datum058.root Elkies28.K28Q001.datum059.root
    17874 17875 17876
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum057 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum057 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum057 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17874, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum058 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum058 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum058 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17875, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum059 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum059 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum059 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17876, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136635) =
      [(17874, 2), (17875, 2), (17876, 2)])

/-- Fully split scalar CSR row 136636, above 198397. -/
theorem row_136636 : ordinaryPi (FullData.A.row (136636 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 198397) := ⟨Elkies28.K28Q001.datum063.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136636 : Fin 149155) 198397
    Elkies28.K28Q001.datum063.translatedRoot Elkies28.K28Q001.datum064.translatedRoot Elkies28.K28Q001.datum065.translatedRoot
    Elkies28.K28Q001.datum063.exponent Elkies28.K28Q001.datum064.exponent Elkies28.K28Q001.datum065.exponent
    Elkies28.K28Q001.datum063.root Elkies28.K28Q001.datum064.root Elkies28.K28Q001.datum065.root
    17880 17881 17882
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum063 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum063 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum063 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17880, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum064 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum064 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum064 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17881, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum065 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum065 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum065 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17882, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136636) =
      [(17880, 2), (17881, 2), (17882, 2)])

/-- Fully split scalar CSR row 136637, above 198427. -/
theorem row_136637 : ordinaryPi (FullData.A.row (136637 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 198427) := ⟨Elkies28.K28Q001.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136637 : Fin 149155) 198427
    Elkies28.K28Q001.datum067.translatedRoot Elkies28.K28Q001.datum068.translatedRoot Elkies28.K28Q001.datum069.translatedRoot
    Elkies28.K28Q001.datum067.exponent Elkies28.K28Q001.datum068.exponent Elkies28.K28Q001.datum069.exponent
    Elkies28.K28Q001.datum067.root Elkies28.K28Q001.datum068.root Elkies28.K28Q001.datum069.root
    17884 17885 17886
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum067 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum067 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum067 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17884, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum068 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum068 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum068 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17885, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum069 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum069 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum069 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17886, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136637) =
      [(17884, 2), (17885, 2), (17886, 2)])

/-- Fully split scalar CSR row 136638, above 198463. -/
theorem row_136638 : ordinaryPi (FullData.A.row (136638 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 198463) := ⟨Elkies28.K28Q001.datum071.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136638 : Fin 149155) 198463
    Elkies28.K28Q001.datum071.translatedRoot Elkies28.K28Q001.datum072.translatedRoot Elkies28.K28Q001.datum073.translatedRoot
    Elkies28.K28Q001.datum071.exponent Elkies28.K28Q001.datum072.exponent Elkies28.K28Q001.datum073.exponent
    Elkies28.K28Q001.datum071.root Elkies28.K28Q001.datum072.root Elkies28.K28Q001.datum073.root
    17888 17889 17890
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum071 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum071 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum071 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17888, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum072 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum072 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum072 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17889, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum073 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum073 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum073 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17890, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136638) =
      [(17888, 2), (17889, 2), (17890, 2)])

/-- Fully split scalar CSR row 136639, above 198469. -/
theorem row_136639 : ordinaryPi (FullData.A.row (136639 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 198469) := ⟨Elkies28.K28Q001.datum074.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136639 : Fin 149155) 198469
    Elkies28.K28Q001.datum074.translatedRoot Elkies28.K28Q001.datum075.translatedRoot Elkies28.K28Q001.datum076.translatedRoot
    Elkies28.K28Q001.datum074.exponent Elkies28.K28Q001.datum075.exponent Elkies28.K28Q001.datum076.exponent
    Elkies28.K28Q001.datum074.root Elkies28.K28Q001.datum075.root Elkies28.K28Q001.datum076.root
    17891 17892 17893
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum074 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum074 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum074 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17891, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum075 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum075 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum075 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17892, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum076 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum076 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum076 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17893, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136639) =
      [(17891, 2), (17892, 2), (17893, 2)])

/-- Fully split scalar CSR row 136640, above 198589. -/
theorem row_136640 : ordinaryPi (FullData.A.row (136640 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 198589) := ⟨Elkies28.K28Q001.datum079.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136640 : Fin 149155) 198589
    Elkies28.K28Q001.datum079.translatedRoot Elkies28.K28Q001.datum080.translatedRoot Elkies28.K28Q001.datum081.translatedRoot
    Elkies28.K28Q001.datum079.exponent Elkies28.K28Q001.datum080.exponent Elkies28.K28Q001.datum081.exponent
    Elkies28.K28Q001.datum079.root Elkies28.K28Q001.datum080.root Elkies28.K28Q001.datum081.root
    17896 17897 17898
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum079 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum079 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum079 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17896, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum080 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum080 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum080 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17897, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum081 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum081 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum081 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17898, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136640) =
      [(17896, 2), (17897, 2), (17898, 2)])

/-- Fully split scalar CSR row 136641, above 198599. -/
theorem row_136641 : ordinaryPi (FullData.A.row (136641 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 198599) := ⟨Elkies28.K28Q001.datum082.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136641 : Fin 149155) 198599
    Elkies28.K28Q001.datum082.translatedRoot Elkies28.K28Q001.datum083.translatedRoot Elkies28.K28Q001.datum084.translatedRoot
    Elkies28.K28Q001.datum082.exponent Elkies28.K28Q001.datum083.exponent Elkies28.K28Q001.datum084.exponent
    Elkies28.K28Q001.datum082.root Elkies28.K28Q001.datum083.root Elkies28.K28Q001.datum084.root
    17899 17900 17901
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum082 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum082 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum082 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17899, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum083 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum083 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum083 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17900, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum084 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum084 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum084 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17901, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136641) =
      [(17899, 2), (17900, 2), (17901, 2)])

/-- Fully split scalar CSR row 136642, above 198623. -/
theorem row_136642 : ordinaryPi (FullData.A.row (136642 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 198623) := ⟨Elkies28.K28Q001.datum085.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136642 : Fin 149155) 198623
    Elkies28.K28Q001.datum085.translatedRoot Elkies28.K28Q001.datum086.translatedRoot Elkies28.K28Q001.datum087.translatedRoot
    Elkies28.K28Q001.datum085.exponent Elkies28.K28Q001.datum086.exponent Elkies28.K28Q001.datum087.exponent
    Elkies28.K28Q001.datum085.root Elkies28.K28Q001.datum086.root Elkies28.K28Q001.datum087.root
    17902 17903 17904
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum085 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum085 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum085 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17902, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum086 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum086 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum086 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17903, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum087 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum087 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum087 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17904, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136642) =
      [(17902, 2), (17903, 2), (17904, 2)])

/-- Fully split scalar CSR row 136643, above 198769. -/
theorem row_136643 : ordinaryPi (FullData.A.row (136643 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 198769) := ⟨Elkies28.K28Q001.datum095.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136643 : Fin 149155) 198769
    Elkies28.K28Q001.datum095.translatedRoot Elkies28.K28Q001.datum096.translatedRoot Elkies28.K28Q001.datum097.translatedRoot
    Elkies28.K28Q001.datum095.exponent Elkies28.K28Q001.datum096.exponent Elkies28.K28Q001.datum097.exponent
    Elkies28.K28Q001.datum095.root Elkies28.K28Q001.datum096.root Elkies28.K28Q001.datum097.root
    17912 17913 17914
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum095 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum095 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum095 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17912, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum096 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum096 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum096 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17913, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum097 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum097 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum097 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17914, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136643) =
      [(17912, 2), (17913, 2), (17914, 2)])

/-- Fully split scalar CSR row 136644, above 198851. -/
theorem row_136644 : ordinaryPi (FullData.A.row (136644 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 198851) := ⟨Elkies28.K28Q001.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136644 : Fin 149155) 198851
    Elkies28.K28Q001.datum103.translatedRoot Elkies28.K28Q001.datum104.translatedRoot Elkies28.K28Q001.datum105.translatedRoot
    Elkies28.K28Q001.datum103.exponent Elkies28.K28Q001.datum104.exponent Elkies28.K28Q001.datum105.exponent
    Elkies28.K28Q001.datum103.root Elkies28.K28Q001.datum104.root Elkies28.K28Q001.datum105.root
    17920 17921 17922
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum103 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum103 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum103 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17920, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum104 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum104 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum104 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17921, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum105 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum105 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum105 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17922, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136644) =
      [(17920, 2), (17921, 2), (17922, 2)])

/-- Fully split scalar CSR row 136645, above 198899. -/
theorem row_136645 : ordinaryPi (FullData.A.row (136645 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 198899) := ⟨Elkies28.K28Q001.datum106.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136645 : Fin 149155) 198899
    Elkies28.K28Q001.datum106.translatedRoot Elkies28.K28Q001.datum107.translatedRoot Elkies28.K28Q001.datum108.translatedRoot
    Elkies28.K28Q001.datum106.exponent Elkies28.K28Q001.datum107.exponent Elkies28.K28Q001.datum108.exponent
    Elkies28.K28Q001.datum106.root Elkies28.K28Q001.datum107.root Elkies28.K28Q001.datum108.root
    17923 17924 17925
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum106 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum106 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum106 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17923, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum107 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum107 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum107 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17924, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum108 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum108 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum108 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17925, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136645) =
      [(17923, 2), (17924, 2), (17925, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
