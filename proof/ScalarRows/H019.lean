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
/-- Fully split scalar CSR row 135546, above 121633. -/
theorem row_135546 : ordinaryPi (FullData.A.row (135546 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 121633) := ⟨Elkies28.K28R057.datum048.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135546 : Fin 149155) 121633
    Elkies28.K28R057.datum048.translatedRoot Elkies28.K28R057.datum049.translatedRoot Elkies28.K28R057.datum050.translatedRoot
    Elkies28.K28R057.datum048.exponent Elkies28.K28R057.datum049.exponent Elkies28.K28R057.datum050.exponent
    Elkies28.K28R057.datum048.root Elkies28.K28R057.datum049.root Elkies28.K28R057.datum050.root
    11465 11466 11467
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum048 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum048 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum048 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11465, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum049 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum049 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum049 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11466, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum050 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum050 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum050 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11467, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135546) =
      [(11465, 2), (11466, 2), (11467, 2)])

/-- Fully split scalar CSR row 135547, above 121721. -/
theorem row_135547 : ordinaryPi (FullData.A.row (135547 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 121721) := ⟨Elkies28.K28R057.datum055.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135547 : Fin 149155) 121721
    Elkies28.K28R057.datum055.translatedRoot Elkies28.K28R057.datum056.translatedRoot Elkies28.K28R057.datum057.translatedRoot
    Elkies28.K28R057.datum055.exponent Elkies28.K28R057.datum056.exponent Elkies28.K28R057.datum057.exponent
    Elkies28.K28R057.datum055.root Elkies28.K28R057.datum056.root Elkies28.K28R057.datum057.root
    11472 11473 11474
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum055 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum055 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum055 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11472, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum056 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum056 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum056 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11473, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum057 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum057 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum057 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11474, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135547) =
      [(11472, 2), (11473, 2), (11474, 2)])

/-- Fully split scalar CSR row 135548, above 121727. -/
theorem row_135548 : ordinaryPi (FullData.A.row (135548 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 121727) := ⟨Elkies28.K28R057.datum058.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135548 : Fin 149155) 121727
    Elkies28.K28R057.datum058.translatedRoot Elkies28.K28R057.datum059.translatedRoot Elkies28.K28R057.datum060.translatedRoot
    Elkies28.K28R057.datum058.exponent Elkies28.K28R057.datum059.exponent Elkies28.K28R057.datum060.exponent
    Elkies28.K28R057.datum058.root Elkies28.K28R057.datum059.root Elkies28.K28R057.datum060.root
    11475 11476 11477
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum058 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum058 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum058 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11475, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum059 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum059 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum059 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11476, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum060 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum060 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum060 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11477, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135548) =
      [(11475, 2), (11476, 2), (11477, 2)])

/-- Fully split scalar CSR row 135549, above 121843. -/
theorem row_135549 : ordinaryPi (FullData.A.row (135549 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 121843) := ⟨Elkies28.K28R057.datum062.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135549 : Fin 149155) 121843
    Elkies28.K28R057.datum062.translatedRoot Elkies28.K28R057.datum063.translatedRoot Elkies28.K28R057.datum064.translatedRoot
    Elkies28.K28R057.datum062.exponent Elkies28.K28R057.datum063.exponent Elkies28.K28R057.datum064.exponent
    Elkies28.K28R057.datum062.root Elkies28.K28R057.datum063.root Elkies28.K28R057.datum064.root
    11479 11480 11481
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum062 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum062 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum062 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11479, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum063 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum063 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum063 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11480, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum064 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum064 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum064 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11481, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135549) =
      [(11479, 2), (11480, 2), (11481, 2)])

/-- Fully split scalar CSR row 135550, above 121949. -/
theorem row_135550 : ordinaryPi (FullData.A.row (135550 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 121949) := ⟨Elkies28.K28R057.datum072.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135550 : Fin 149155) 121949
    Elkies28.K28R057.datum072.translatedRoot Elkies28.K28R057.datum073.translatedRoot Elkies28.K28R057.datum074.translatedRoot
    Elkies28.K28R057.datum072.exponent Elkies28.K28R057.datum073.exponent Elkies28.K28R057.datum074.exponent
    Elkies28.K28R057.datum072.root Elkies28.K28R057.datum073.root Elkies28.K28R057.datum074.root
    11489 11490 11491
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum072 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum072 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum072 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11489, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum073 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum073 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum073 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11490, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum074 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum074 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum074 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11491, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135550) =
      [(11489, 2), (11490, 2), (11491, 2)])

/-- Fully split scalar CSR row 135551, above 122051. -/
theorem row_135551 : ordinaryPi (FullData.A.row (135551 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 122051) := ⟨Elkies28.K28R057.datum082.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135551 : Fin 149155) 122051
    Elkies28.K28R057.datum082.translatedRoot Elkies28.K28R057.datum083.translatedRoot Elkies28.K28R057.datum084.translatedRoot
    Elkies28.K28R057.datum082.exponent Elkies28.K28R057.datum083.exponent Elkies28.K28R057.datum084.exponent
    Elkies28.K28R057.datum082.root Elkies28.K28R057.datum083.root Elkies28.K28R057.datum084.root
    11499 11500 11501
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum082 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum082 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum082 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11499, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum083 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum083 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum083 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11500, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum084 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum084 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum084 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11501, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135551) =
      [(11499, 2), (11500, 2), (11501, 2)])

/-- Fully split scalar CSR row 135552, above 122069. -/
theorem row_135552 : ordinaryPi (FullData.A.row (135552 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 122069) := ⟨Elkies28.K28R057.datum085.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135552 : Fin 149155) 122069
    Elkies28.K28R057.datum085.translatedRoot Elkies28.K28R057.datum086.translatedRoot Elkies28.K28R057.datum087.translatedRoot
    Elkies28.K28R057.datum085.exponent Elkies28.K28R057.datum086.exponent Elkies28.K28R057.datum087.exponent
    Elkies28.K28R057.datum085.root Elkies28.K28R057.datum086.root Elkies28.K28R057.datum087.root
    11502 11503 11504
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum085 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum085 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum085 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11502, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum086 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum086 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum086 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11503, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum087 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum087 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum087 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11504, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135552) =
      [(11502, 2), (11503, 2), (11504, 2)])

/-- Fully split scalar CSR row 135553, above 122149. -/
theorem row_135553 : ordinaryPi (FullData.A.row (135553 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 122149) := ⟨Elkies28.K28R057.datum089.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135553 : Fin 149155) 122149
    Elkies28.K28R057.datum089.translatedRoot Elkies28.K28R057.datum090.translatedRoot Elkies28.K28R057.datum091.translatedRoot
    Elkies28.K28R057.datum089.exponent Elkies28.K28R057.datum090.exponent Elkies28.K28R057.datum091.exponent
    Elkies28.K28R057.datum089.root Elkies28.K28R057.datum090.root Elkies28.K28R057.datum091.root
    11506 11507 11508
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum089 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum089 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum089 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11506, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum090 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum090 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum090 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11507, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum091 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum091 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum091 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11508, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135553) =
      [(11506, 2), (11507, 2), (11508, 2)])

/-- Fully split scalar CSR row 135554, above 122231. -/
theorem row_135554 : ordinaryPi (FullData.A.row (135554 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 122231) := ⟨Elkies28.K28R057.datum096.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135554 : Fin 149155) 122231
    Elkies28.K28R057.datum096.translatedRoot Elkies28.K28R057.datum097.translatedRoot Elkies28.K28R057.datum098.translatedRoot
    Elkies28.K28R057.datum096.exponent Elkies28.K28R057.datum097.exponent Elkies28.K28R057.datum098.exponent
    Elkies28.K28R057.datum096.root Elkies28.K28R057.datum097.root Elkies28.K28R057.datum098.root
    11513 11514 11515
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum096 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum096 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum096 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11513, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum097 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum097 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum097 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11514, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum098 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum098 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum098 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11515, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135554) =
      [(11513, 2), (11514, 2), (11515, 2)])

/-- Fully split scalar CSR row 135555, above 122263. -/
theorem row_135555 : ordinaryPi (FullData.A.row (135555 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 122263) := ⟨Elkies28.K28R057.datum100.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135555 : Fin 149155) 122263
    Elkies28.K28R057.datum100.translatedRoot Elkies28.K28R057.datum101.translatedRoot Elkies28.K28R057.datum102.translatedRoot
    Elkies28.K28R057.datum100.exponent Elkies28.K28R057.datum101.exponent Elkies28.K28R057.datum102.exponent
    Elkies28.K28R057.datum100.root Elkies28.K28R057.datum101.root Elkies28.K28R057.datum102.root
    11517 11518 11519
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum100 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum100 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum100 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11517, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum101 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum101 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum101 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11518, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum102 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum102 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum102 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11519, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135555) =
      [(11517, 2), (11518, 2), (11519, 2)])

/-- Fully split scalar CSR row 135556, above 122527. -/
theorem row_135556 : ordinaryPi (FullData.A.row (135556 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 122527) := ⟨Elkies28.K28R057.datum123.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135556 : Fin 149155) 122527
    Elkies28.K28R057.datum123.translatedRoot Elkies28.K28R057.datum124.translatedRoot Elkies28.K28R057.datum125.translatedRoot
    Elkies28.K28R057.datum123.exponent Elkies28.K28R057.datum124.exponent Elkies28.K28R057.datum125.exponent
    Elkies28.K28R057.datum123.root Elkies28.K28R057.datum124.root Elkies28.K28R057.datum125.root
    11540 11541 11542
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum123 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum123 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum123 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11540, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum124 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum124 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum124 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11541, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum125 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum125 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum125 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11542, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135556) =
      [(11540, 2), (11541, 2), (11542, 2)])

/-- Fully split scalar CSR row 135557, above 122653. -/
theorem row_135557 : ordinaryPi (FullData.A.row (135557 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 122653) := ⟨Elkies28.K28R057.datum131.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135557 : Fin 149155) 122653
    Elkies28.K28R057.datum131.translatedRoot Elkies28.K28R057.datum132.translatedRoot Elkies28.K28R057.datum133.translatedRoot
    Elkies28.K28R057.datum131.exponent Elkies28.K28R057.datum132.exponent Elkies28.K28R057.datum133.exponent
    Elkies28.K28R057.datum131.root Elkies28.K28R057.datum132.root Elkies28.K28R057.datum133.root
    11548 11549 11550
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum131 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum131 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum131 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11548, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum132 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum132 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum132 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11549, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum133 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum133 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum133 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11550, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135557) =
      [(11548, 2), (11549, 2), (11550, 2)])

/-- Fully split scalar CSR row 135558, above 122663. -/
theorem row_135558 : ordinaryPi (FullData.A.row (135558 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 122663) := ⟨Elkies28.K28R057.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135558 : Fin 149155) 122663
    Elkies28.K28R057.datum134.translatedRoot Elkies28.K28R057.datum135.translatedRoot Elkies28.K28R057.datum136.translatedRoot
    Elkies28.K28R057.datum134.exponent Elkies28.K28R057.datum135.exponent Elkies28.K28R057.datum136.exponent
    Elkies28.K28R057.datum134.root Elkies28.K28R057.datum135.root Elkies28.K28R057.datum136.root
    11551 11552 11553
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum134 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum134 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum134 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11551, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum135 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum135 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum135 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11552, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum136 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum136 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum136 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11553, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135558) =
      [(11551, 2), (11552, 2), (11553, 2)])

/-- Fully split scalar CSR row 135559, above 122701. -/
theorem row_135559 : ordinaryPi (FullData.A.row (135559 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 122701) := ⟨Elkies28.K28R057.datum138.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135559 : Fin 149155) 122701
    Elkies28.K28R057.datum138.translatedRoot Elkies28.K28R057.datum139.translatedRoot Elkies28.K28R057.datum140.translatedRoot
    Elkies28.K28R057.datum138.exponent Elkies28.K28R057.datum139.exponent Elkies28.K28R057.datum140.exponent
    Elkies28.K28R057.datum138.root Elkies28.K28R057.datum139.root Elkies28.K28R057.datum140.root
    11555 11556 11557
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum138 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum138 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum138 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11555, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum139 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum139 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum139 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11556, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum140 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum140 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum140 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11557, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135559) =
      [(11555, 2), (11556, 2), (11557, 2)])

/-- Fully split scalar CSR row 135560, above 122719. -/
theorem row_135560 : ordinaryPi (FullData.A.row (135560 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 122719) := ⟨Elkies28.K28R057.datum141.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135560 : Fin 149155) 122719
    Elkies28.K28R057.datum141.translatedRoot Elkies28.K28R057.datum142.translatedRoot Elkies28.K28R057.datum143.translatedRoot
    Elkies28.K28R057.datum141.exponent Elkies28.K28R057.datum142.exponent Elkies28.K28R057.datum143.exponent
    Elkies28.K28R057.datum141.root Elkies28.K28R057.datum142.root Elkies28.K28R057.datum143.root
    11558 11559 11560
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum141 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum141 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum141 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11558, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum142 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum142 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum142 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11559, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum143 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum143 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum143 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11560, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135560) =
      [(11558, 2), (11559, 2), (11560, 2)])

/-- Fully split scalar CSR row 135561, above 122867. -/
theorem row_135561 : ordinaryPi (FullData.A.row (135561 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 122867) := ⟨Elkies28.K28R057.datum152.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135561 : Fin 149155) 122867
    Elkies28.K28R057.datum152.translatedRoot Elkies28.K28R057.datum153.translatedRoot Elkies28.K28R057.datum154.translatedRoot
    Elkies28.K28R057.datum152.exponent Elkies28.K28R057.datum153.exponent Elkies28.K28R057.datum154.exponent
    Elkies28.K28R057.datum152.root Elkies28.K28R057.datum153.root Elkies28.K28R057.datum154.root
    11569 11570 11571
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum152 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum152 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum152 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11569, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum153 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum153 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum153 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11570, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum154 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum154 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum154 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11571, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135561) =
      [(11569, 2), (11570, 2), (11571, 2)])

/-- Fully split scalar CSR row 135562, above 122891. -/
theorem row_135562 : ordinaryPi (FullData.A.row (135562 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 122891) := ⟨Elkies28.K28R057.datum156.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135562 : Fin 149155) 122891
    Elkies28.K28R057.datum156.translatedRoot Elkies28.K28R057.datum157.translatedRoot Elkies28.K28R057.datum158.translatedRoot
    Elkies28.K28R057.datum156.exponent Elkies28.K28R057.datum157.exponent Elkies28.K28R057.datum158.exponent
    Elkies28.K28R057.datum156.root Elkies28.K28R057.datum157.root Elkies28.K28R057.datum158.root
    11573 11574 11575
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum156 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum156 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum156 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11573, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum157 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum157 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum157 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11574, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum158 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum158 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum158 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11575, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135562) =
      [(11573, 2), (11574, 2), (11575, 2)])

/-- Fully split scalar CSR row 135563, above 122957. -/
theorem row_135563 : ordinaryPi (FullData.A.row (135563 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 122957) := ⟨Elkies28.K28R057.datum162.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135563 : Fin 149155) 122957
    Elkies28.K28R057.datum162.translatedRoot Elkies28.K28R057.datum163.translatedRoot Elkies28.K28R057.datum164.translatedRoot
    Elkies28.K28R057.datum162.exponent Elkies28.K28R057.datum163.exponent Elkies28.K28R057.datum164.exponent
    Elkies28.K28R057.datum162.root Elkies28.K28R057.datum163.root Elkies28.K28R057.datum164.root
    11579 11580 11581
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum162 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum162 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum162 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11579, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum163 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum163 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum163 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11580, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum164 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum164 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum164 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11581, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135563) =
      [(11579, 2), (11580, 2), (11581, 2)])

/-- Fully split scalar CSR row 135564, above 123091. -/
theorem row_135564 : ordinaryPi (FullData.A.row (135564 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 123091) := ⟨Elkies28.K28R057.datum172.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135564 : Fin 149155) 123091
    Elkies28.K28R057.datum172.translatedRoot Elkies28.K28R057.datum173.translatedRoot Elkies28.K28R057.datum174.translatedRoot
    Elkies28.K28R057.datum172.exponent Elkies28.K28R057.datum173.exponent Elkies28.K28R057.datum174.exponent
    Elkies28.K28R057.datum172.root Elkies28.K28R057.datum173.root Elkies28.K28R057.datum174.root
    11589 11590 11591
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum172 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum172 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum172 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11589, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum173 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum173 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum173 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11590, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum174 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum174 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum174 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11591, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135564) =
      [(11589, 2), (11590, 2), (11591, 2)])

/-- Fully split scalar CSR row 135565, above 123143. -/
theorem row_135565 : ordinaryPi (FullData.A.row (135565 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 123143) := ⟨Elkies28.K28R057.datum177.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135565 : Fin 149155) 123143
    Elkies28.K28R057.datum177.translatedRoot Elkies28.K28R057.datum178.translatedRoot Elkies28.K28R057.datum179.translatedRoot
    Elkies28.K28R057.datum177.exponent Elkies28.K28R057.datum178.exponent Elkies28.K28R057.datum179.exponent
    Elkies28.K28R057.datum177.root Elkies28.K28R057.datum178.root Elkies28.K28R057.datum179.root
    11594 11595 11596
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum177 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum177 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum177 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11594, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum178 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum178 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum178 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11595, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum179 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum179 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum179 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11596, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135565) =
      [(11594, 2), (11595, 2), (11596, 2)])

/-- Fully split scalar CSR row 135566, above 123203. -/
theorem row_135566 : ordinaryPi (FullData.A.row (135566 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 123203) := ⟨Elkies28.K28R057.datum180.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135566 : Fin 149155) 123203
    Elkies28.K28R057.datum180.translatedRoot Elkies28.K28R057.datum181.translatedRoot Elkies28.K28R057.datum182.translatedRoot
    Elkies28.K28R057.datum180.exponent Elkies28.K28R057.datum181.exponent Elkies28.K28R057.datum182.exponent
    Elkies28.K28R057.datum180.root Elkies28.K28R057.datum181.root Elkies28.K28R057.datum182.root
    11597 11598 11599
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum180 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum180 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum180 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11597, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum181 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum181 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum181 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11598, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum182 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum182 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum182 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11599, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135566) =
      [(11597, 2), (11598, 2), (11599, 2)])

/-- Fully split scalar CSR row 135567, above 123239. -/
theorem row_135567 : ordinaryPi (FullData.A.row (135567 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 123239) := ⟨Elkies28.K28R057.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135567 : Fin 149155) 123239
    Elkies28.K28R057.datum185.translatedRoot Elkies28.K28R057.datum186.translatedRoot Elkies28.K28R057.datum187.translatedRoot
    Elkies28.K28R057.datum185.exponent Elkies28.K28R057.datum186.exponent Elkies28.K28R057.datum187.exponent
    Elkies28.K28R057.datum185.root Elkies28.K28R057.datum186.root Elkies28.K28R057.datum187.root
    11602 11603 11604
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum185 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum185 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum185 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11602, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum186 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum186 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum186 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11603, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum187 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum187 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum187 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11604, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135567) =
      [(11602, 2), (11603, 2), (11604, 2)])

/-- Fully split scalar CSR row 135568, above 123377. -/
theorem row_135568 : ordinaryPi (FullData.A.row (135568 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 123377) := ⟨Elkies28.K28R057.datum192.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135568 : Fin 149155) 123377
    Elkies28.K28R057.datum192.translatedRoot Elkies28.K28R057.datum193.translatedRoot Elkies28.K28R057.datum194.translatedRoot
    Elkies28.K28R057.datum192.exponent Elkies28.K28R057.datum193.exponent Elkies28.K28R057.datum194.exponent
    Elkies28.K28R057.datum192.root Elkies28.K28R057.datum193.root Elkies28.K28R057.datum194.root
    11609 11610 11611
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum192 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum192 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum192 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11609, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum193 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum193 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum193 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11610, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum194 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum194 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum194 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11611, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135568) =
      [(11609, 2), (11610, 2), (11611, 2)])

/-- Fully split scalar CSR row 135569, above 123419. -/
theorem row_135569 : ordinaryPi (FullData.A.row (135569 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 123419) := ⟨Elkies28.K28R057.datum199.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135569 : Fin 149155) 123419
    Elkies28.K28R057.datum199.translatedRoot Elkies28.K28R058.datum000.translatedRoot Elkies28.K28R058.datum001.translatedRoot
    Elkies28.K28R057.datum199.exponent Elkies28.K28R058.datum000.exponent Elkies28.K28R058.datum001.exponent
    Elkies28.K28R057.datum199.root Elkies28.K28R058.datum000.root Elkies28.K28R058.datum001.root
    11616 11617 11618
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum199 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum199 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum199 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11616, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum000 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum000 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum000 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11617, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum001 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum001 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum001 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11618, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135569) =
      [(11616, 2), (11617, 2), (11618, 2)])

/-- Fully split scalar CSR row 135570, above 123503. -/
theorem row_135570 : ordinaryPi (FullData.A.row (135570 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 123503) := ⟨Elkies28.K28R058.datum006.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135570 : Fin 149155) 123503
    Elkies28.K28R058.datum006.translatedRoot Elkies28.K28R058.datum007.translatedRoot Elkies28.K28R058.datum008.translatedRoot
    Elkies28.K28R058.datum006.exponent Elkies28.K28R058.datum007.exponent Elkies28.K28R058.datum008.exponent
    Elkies28.K28R058.datum006.root Elkies28.K28R058.datum007.root Elkies28.K28R058.datum008.root
    11623 11624 11625
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum006 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum006 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum006 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11623, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum007 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum007 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum007 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11624, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum008 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum008 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum008 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11625, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135570) =
      [(11623, 2), (11624, 2), (11625, 2)])

/-- Fully split scalar CSR row 135571, above 123517. -/
theorem row_135571 : ordinaryPi (FullData.A.row (135571 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 123517) := ⟨Elkies28.K28R058.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135571 : Fin 149155) 123517
    Elkies28.K28R058.datum009.translatedRoot Elkies28.K28R058.datum010.translatedRoot Elkies28.K28R058.datum011.translatedRoot
    Elkies28.K28R058.datum009.exponent Elkies28.K28R058.datum010.exponent Elkies28.K28R058.datum011.exponent
    Elkies28.K28R058.datum009.root Elkies28.K28R058.datum010.root Elkies28.K28R058.datum011.root
    11626 11627 11628
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum009 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum009 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum009 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11626, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum010 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum010 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum010 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11627, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum011 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum011 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum011 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11628, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135571) =
      [(11626, 2), (11627, 2), (11628, 2)])

/-- Fully split scalar CSR row 135572, above 123547. -/
theorem row_135572 : ordinaryPi (FullData.A.row (135572 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 123547) := ⟨Elkies28.K28R058.datum013.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135572 : Fin 149155) 123547
    Elkies28.K28R058.datum013.translatedRoot Elkies28.K28R058.datum014.translatedRoot Elkies28.K28R058.datum015.translatedRoot
    Elkies28.K28R058.datum013.exponent Elkies28.K28R058.datum014.exponent Elkies28.K28R058.datum015.exponent
    Elkies28.K28R058.datum013.root Elkies28.K28R058.datum014.root Elkies28.K28R058.datum015.root
    11630 11631 11632
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum013 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum013 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum013 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11630, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum014 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum014 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum014 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11631, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum015 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum015 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum015 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11632, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135572) =
      [(11630, 2), (11631, 2), (11632, 2)])

/-- Fully split scalar CSR row 135573, above 123553. -/
theorem row_135573 : ordinaryPi (FullData.A.row (135573 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 123553) := ⟨Elkies28.K28R058.datum016.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135573 : Fin 149155) 123553
    Elkies28.K28R058.datum016.translatedRoot Elkies28.K28R058.datum017.translatedRoot Elkies28.K28R058.datum018.translatedRoot
    Elkies28.K28R058.datum016.exponent Elkies28.K28R058.datum017.exponent Elkies28.K28R058.datum018.exponent
    Elkies28.K28R058.datum016.root Elkies28.K28R058.datum017.root Elkies28.K28R058.datum018.root
    11633 11634 11635
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum016 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum016 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum016 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11633, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum017 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum017 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum017 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11634, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum018 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum018 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum018 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11635, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135573) =
      [(11633, 2), (11634, 2), (11635, 2)])

/-- Fully split scalar CSR row 135574, above 123593. -/
theorem row_135574 : ordinaryPi (FullData.A.row (135574 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 123593) := ⟨Elkies28.K28R058.datum020.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135574 : Fin 149155) 123593
    Elkies28.K28R058.datum020.translatedRoot Elkies28.K28R058.datum021.translatedRoot Elkies28.K28R058.datum022.translatedRoot
    Elkies28.K28R058.datum020.exponent Elkies28.K28R058.datum021.exponent Elkies28.K28R058.datum022.exponent
    Elkies28.K28R058.datum020.root Elkies28.K28R058.datum021.root Elkies28.K28R058.datum022.root
    11637 11638 11639
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum020 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum020 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum020 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11637, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum021 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum021 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum021 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11638, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum022 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum022 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum022 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11639, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135574) =
      [(11637, 2), (11638, 2), (11639, 2)])

/-- Fully split scalar CSR row 135575, above 123631. -/
theorem row_135575 : ordinaryPi (FullData.A.row (135575 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 123631) := ⟨Elkies28.K28R058.datum025.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135575 : Fin 149155) 123631
    Elkies28.K28R058.datum025.translatedRoot Elkies28.K28R058.datum026.translatedRoot Elkies28.K28R058.datum027.translatedRoot
    Elkies28.K28R058.datum025.exponent Elkies28.K28R058.datum026.exponent Elkies28.K28R058.datum027.exponent
    Elkies28.K28R058.datum025.root Elkies28.K28R058.datum026.root Elkies28.K28R058.datum027.root
    11642 11643 11644
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum025 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum025 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum025 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11642, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum026 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum026 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum026 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11643, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum027 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum027 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum027 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11644, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135575) =
      [(11642, 2), (11643, 2), (11644, 2)])

/-- Fully split scalar CSR row 135576, above 123637. -/
theorem row_135576 : ordinaryPi (FullData.A.row (135576 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 123637) := ⟨Elkies28.K28R058.datum028.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135576 : Fin 149155) 123637
    Elkies28.K28R058.datum028.translatedRoot Elkies28.K28R058.datum029.translatedRoot Elkies28.K28R058.datum030.translatedRoot
    Elkies28.K28R058.datum028.exponent Elkies28.K28R058.datum029.exponent Elkies28.K28R058.datum030.exponent
    Elkies28.K28R058.datum028.root Elkies28.K28R058.datum029.root Elkies28.K28R058.datum030.root
    11645 11646 11647
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum028 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum028 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum028 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11645, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum029 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum029 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum029 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11646, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum030 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum030 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum030 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11647, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135576) =
      [(11645, 2), (11646, 2), (11647, 2)])

/-- Fully split scalar CSR row 135577, above 123667. -/
theorem row_135577 : ordinaryPi (FullData.A.row (135577 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 123667) := ⟨Elkies28.K28R058.datum032.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135577 : Fin 149155) 123667
    Elkies28.K28R058.datum032.translatedRoot Elkies28.K28R058.datum033.translatedRoot Elkies28.K28R058.datum034.translatedRoot
    Elkies28.K28R058.datum032.exponent Elkies28.K28R058.datum033.exponent Elkies28.K28R058.datum034.exponent
    Elkies28.K28R058.datum032.root Elkies28.K28R058.datum033.root Elkies28.K28R058.datum034.root
    11649 11650 11651
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum032 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum032 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum032 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11649, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum033 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum033 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum033 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11650, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum034 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum034 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum034 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11651, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135577) =
      [(11649, 2), (11650, 2), (11651, 2)])

/-- Fully split scalar CSR row 135578, above 123719. -/
theorem row_135578 : ordinaryPi (FullData.A.row (135578 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 123719) := ⟨Elkies28.K28R058.datum037.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135578 : Fin 149155) 123719
    Elkies28.K28R058.datum037.translatedRoot Elkies28.K28R058.datum038.translatedRoot Elkies28.K28R058.datum039.translatedRoot
    Elkies28.K28R058.datum037.exponent Elkies28.K28R058.datum038.exponent Elkies28.K28R058.datum039.exponent
    Elkies28.K28R058.datum037.root Elkies28.K28R058.datum038.root Elkies28.K28R058.datum039.root
    11654 11655 11656
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum037 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum037 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum037 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11654, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum038 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum038 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum038 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11655, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum039 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum039 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum039 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11656, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135578) =
      [(11654, 2), (11655, 2), (11656, 2)])

/-- Fully split scalar CSR row 135579, above 123737. -/
theorem row_135579 : ordinaryPi (FullData.A.row (135579 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 123737) := ⟨Elkies28.K28R058.datum040.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135579 : Fin 149155) 123737
    Elkies28.K28R058.datum040.translatedRoot Elkies28.K28R058.datum041.translatedRoot Elkies28.K28R058.datum042.translatedRoot
    Elkies28.K28R058.datum040.exponent Elkies28.K28R058.datum041.exponent Elkies28.K28R058.datum042.exponent
    Elkies28.K28R058.datum040.root Elkies28.K28R058.datum041.root Elkies28.K28R058.datum042.root
    11657 11658 11659
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum040 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum040 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum040 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11657, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum041 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum041 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum041 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11658, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum042 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum042 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum042 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11659, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135579) =
      [(11657, 2), (11658, 2), (11659, 2)])

/-- Fully split scalar CSR row 135580, above 123829. -/
theorem row_135580 : ordinaryPi (FullData.A.row (135580 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 123829) := ⟨Elkies28.K28R058.datum044.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135580 : Fin 149155) 123829
    Elkies28.K28R058.datum044.translatedRoot Elkies28.K28R058.datum045.translatedRoot Elkies28.K28R058.datum046.translatedRoot
    Elkies28.K28R058.datum044.exponent Elkies28.K28R058.datum045.exponent Elkies28.K28R058.datum046.exponent
    Elkies28.K28R058.datum044.root Elkies28.K28R058.datum045.root Elkies28.K28R058.datum046.root
    11661 11662 11663
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum044 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum044 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum044 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11661, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum045 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum045 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum045 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11662, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum046 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum046 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum046 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11663, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135580) =
      [(11661, 2), (11662, 2), (11663, 2)])

/-- Fully split scalar CSR row 135581, above 123997. -/
theorem row_135581 : ordinaryPi (FullData.A.row (135581 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 123997) := ⟨Elkies28.K28R058.datum055.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135581 : Fin 149155) 123997
    Elkies28.K28R058.datum055.translatedRoot Elkies28.K28R058.datum056.translatedRoot Elkies28.K28R058.datum057.translatedRoot
    Elkies28.K28R058.datum055.exponent Elkies28.K28R058.datum056.exponent Elkies28.K28R058.datum057.exponent
    Elkies28.K28R058.datum055.root Elkies28.K28R058.datum056.root Elkies28.K28R058.datum057.root
    11672 11673 11674
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum055 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum055 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum055 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11672, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum056 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum056 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum056 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11673, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum057 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum057 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum057 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11674, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135581) =
      [(11672, 2), (11673, 2), (11674, 2)])

/-- Fully split scalar CSR row 135582, above 124021. -/
theorem row_135582 : ordinaryPi (FullData.A.row (135582 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 124021) := ⟨Elkies28.K28R058.datum058.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135582 : Fin 149155) 124021
    Elkies28.K28R058.datum058.translatedRoot Elkies28.K28R058.datum059.translatedRoot Elkies28.K28R058.datum060.translatedRoot
    Elkies28.K28R058.datum058.exponent Elkies28.K28R058.datum059.exponent Elkies28.K28R058.datum060.exponent
    Elkies28.K28R058.datum058.root Elkies28.K28R058.datum059.root Elkies28.K28R058.datum060.root
    11675 11676 11677
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum058 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum058 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum058 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11675, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum059 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum059 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum059 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11676, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum060 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum060 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum060 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11677, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135582) =
      [(11675, 2), (11676, 2), (11677, 2)])

/-- Fully split scalar CSR row 135583, above 124097. -/
theorem row_135583 : ordinaryPi (FullData.A.row (135583 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 124097) := ⟨Elkies28.K28R058.datum061.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135583 : Fin 149155) 124097
    Elkies28.K28R058.datum061.translatedRoot Elkies28.K28R058.datum062.translatedRoot Elkies28.K28R058.datum063.translatedRoot
    Elkies28.K28R058.datum061.exponent Elkies28.K28R058.datum062.exponent Elkies28.K28R058.datum063.exponent
    Elkies28.K28R058.datum061.root Elkies28.K28R058.datum062.root Elkies28.K28R058.datum063.root
    11678 11679 11680
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum061 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum061 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum061 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11678, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum062 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum062 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum062 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11679, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum063 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum063 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum063 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11680, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135583) =
      [(11678, 2), (11679, 2), (11680, 2)])

/-- Fully split scalar CSR row 135584, above 124123. -/
theorem row_135584 : ordinaryPi (FullData.A.row (135584 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 124123) := ⟨Elkies28.K28R058.datum064.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135584 : Fin 149155) 124123
    Elkies28.K28R058.datum064.translatedRoot Elkies28.K28R058.datum065.translatedRoot Elkies28.K28R058.datum066.translatedRoot
    Elkies28.K28R058.datum064.exponent Elkies28.K28R058.datum065.exponent Elkies28.K28R058.datum066.exponent
    Elkies28.K28R058.datum064.root Elkies28.K28R058.datum065.root Elkies28.K28R058.datum066.root
    11681 11682 11683
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum064 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum064 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum064 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11681, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum065 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum065 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum065 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11682, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum066 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum066 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum066 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11683, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135584) =
      [(11681, 2), (11682, 2), (11683, 2)])

/-- Fully split scalar CSR row 135585, above 124139. -/
theorem row_135585 : ordinaryPi (FullData.A.row (135585 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 124139) := ⟨Elkies28.K28R058.datum068.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135585 : Fin 149155) 124139
    Elkies28.K28R058.datum068.translatedRoot Elkies28.K28R058.datum069.translatedRoot Elkies28.K28R058.datum070.translatedRoot
    Elkies28.K28R058.datum068.exponent Elkies28.K28R058.datum069.exponent Elkies28.K28R058.datum070.exponent
    Elkies28.K28R058.datum068.root Elkies28.K28R058.datum069.root Elkies28.K28R058.datum070.root
    11685 11686 11687
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum068 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum068 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum068 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11685, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum069 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum069 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum069 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11686, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum070 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum070 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum070 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11687, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135585) =
      [(11685, 2), (11686, 2), (11687, 2)])

/-- Fully split scalar CSR row 135586, above 124147. -/
theorem row_135586 : ordinaryPi (FullData.A.row (135586 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 124147) := ⟨Elkies28.K28R058.datum071.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135586 : Fin 149155) 124147
    Elkies28.K28R058.datum071.translatedRoot Elkies28.K28R058.datum072.translatedRoot Elkies28.K28R058.datum073.translatedRoot
    Elkies28.K28R058.datum071.exponent Elkies28.K28R058.datum072.exponent Elkies28.K28R058.datum073.exponent
    Elkies28.K28R058.datum071.root Elkies28.K28R058.datum072.root Elkies28.K28R058.datum073.root
    11688 11689 11690
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum071 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum071 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum071 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11688, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum072 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum072 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum072 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11689, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum073 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum073 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum073 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11690, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135586) =
      [(11688, 2), (11689, 2), (11690, 2)])

/-- Fully split scalar CSR row 135587, above 124337. -/
theorem row_135587 : ordinaryPi (FullData.A.row (135587 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 124337) := ⟨Elkies28.K28R058.datum083.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135587 : Fin 149155) 124337
    Elkies28.K28R058.datum083.translatedRoot Elkies28.K28R058.datum084.translatedRoot Elkies28.K28R058.datum085.translatedRoot
    Elkies28.K28R058.datum083.exponent Elkies28.K28R058.datum084.exponent Elkies28.K28R058.datum085.exponent
    Elkies28.K28R058.datum083.root Elkies28.K28R058.datum084.root Elkies28.K28R058.datum085.root
    11700 11701 11702
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum083 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum083 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum083 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11700, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum084 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum084 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum084 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11701, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum085 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum085 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum085 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11702, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135587) =
      [(11700, 2), (11701, 2), (11702, 2)])

/-- Fully split scalar CSR row 135588, above 124513. -/
theorem row_135588 : ordinaryPi (FullData.A.row (135588 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 124513) := ⟨Elkies28.K28R058.datum094.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135588 : Fin 149155) 124513
    Elkies28.K28R058.datum094.translatedRoot Elkies28.K28R058.datum095.translatedRoot Elkies28.K28R058.datum096.translatedRoot
    Elkies28.K28R058.datum094.exponent Elkies28.K28R058.datum095.exponent Elkies28.K28R058.datum096.exponent
    Elkies28.K28R058.datum094.root Elkies28.K28R058.datum095.root Elkies28.K28R058.datum096.root
    11711 11712 11713
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum094 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum094 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum094 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11711, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum095 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum095 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum095 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11712, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum096 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum096 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum096 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11713, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135588) =
      [(11711, 2), (11712, 2), (11713, 2)])

/-- Fully split scalar CSR row 135589, above 124561. -/
theorem row_135589 : ordinaryPi (FullData.A.row (135589 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 124561) := ⟨Elkies28.K28R058.datum099.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135589 : Fin 149155) 124561
    Elkies28.K28R058.datum099.translatedRoot Elkies28.K28R058.datum100.translatedRoot Elkies28.K28R058.datum101.translatedRoot
    Elkies28.K28R058.datum099.exponent Elkies28.K28R058.datum100.exponent Elkies28.K28R058.datum101.exponent
    Elkies28.K28R058.datum099.root Elkies28.K28R058.datum100.root Elkies28.K28R058.datum101.root
    11716 11717 11718
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum099 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum099 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum099 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum100 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum100 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum100 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11717, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum101 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum101 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum101 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11718, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135589) =
      [(11716, 2), (11717, 2), (11718, 2)])

/-- Fully split scalar CSR row 135590, above 124567. -/
theorem row_135590 : ordinaryPi (FullData.A.row (135590 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 124567) := ⟨Elkies28.K28R058.datum102.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135590 : Fin 149155) 124567
    Elkies28.K28R058.datum102.translatedRoot Elkies28.K28R058.datum103.translatedRoot Elkies28.K28R058.datum104.translatedRoot
    Elkies28.K28R058.datum102.exponent Elkies28.K28R058.datum103.exponent Elkies28.K28R058.datum104.exponent
    Elkies28.K28R058.datum102.root Elkies28.K28R058.datum103.root Elkies28.K28R058.datum104.root
    11719 11720 11721
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum102 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum102 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum102 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11719, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum103 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum103 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum103 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11720, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum104 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum104 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum104 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11721, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135590) =
      [(11719, 2), (11720, 2), (11721, 2)])

/-- Fully split scalar CSR row 135591, above 124771. -/
theorem row_135591 : ordinaryPi (FullData.A.row (135591 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 124771) := ⟨Elkies28.K28R058.datum115.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135591 : Fin 149155) 124771
    Elkies28.K28R058.datum115.translatedRoot Elkies28.K28R058.datum116.translatedRoot Elkies28.K28R058.datum117.translatedRoot
    Elkies28.K28R058.datum115.exponent Elkies28.K28R058.datum116.exponent Elkies28.K28R058.datum117.exponent
    Elkies28.K28R058.datum115.root Elkies28.K28R058.datum116.root Elkies28.K28R058.datum117.root
    11732 11733 11734
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum115 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum115 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum115 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11732, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum116 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum116 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum116 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11733, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum117 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum117 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum117 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11734, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135591) =
      [(11732, 2), (11733, 2), (11734, 2)])

/-- Fully split scalar CSR row 135592, above 124823. -/
theorem row_135592 : ordinaryPi (FullData.A.row (135592 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 124823) := ⟨Elkies28.K28R058.datum122.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135592 : Fin 149155) 124823
    Elkies28.K28R058.datum122.translatedRoot Elkies28.K28R058.datum123.translatedRoot Elkies28.K28R058.datum124.translatedRoot
    Elkies28.K28R058.datum122.exponent Elkies28.K28R058.datum123.exponent Elkies28.K28R058.datum124.exponent
    Elkies28.K28R058.datum122.root Elkies28.K28R058.datum123.root Elkies28.K28R058.datum124.root
    11739 11740 11741
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum122 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum122 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum122 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11739, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum123 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum123 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum123 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11740, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum124 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum124 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum124 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11741, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135592) =
      [(11739, 2), (11740, 2), (11741, 2)])

/-- Fully split scalar CSR row 135593, above 125107. -/
theorem row_135593 : ordinaryPi (FullData.A.row (135593 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 125107) := ⟨Elkies28.K28R058.datum136.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135593 : Fin 149155) 125107
    Elkies28.K28R058.datum136.translatedRoot Elkies28.K28R058.datum137.translatedRoot Elkies28.K28R058.datum138.translatedRoot
    Elkies28.K28R058.datum136.exponent Elkies28.K28R058.datum137.exponent Elkies28.K28R058.datum138.exponent
    Elkies28.K28R058.datum136.root Elkies28.K28R058.datum137.root Elkies28.K28R058.datum138.root
    11753 11754 11755
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum136 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum136 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum136 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11753, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum137 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum137 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum137 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11754, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum138 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum138 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum138 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11755, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135593) =
      [(11753, 2), (11754, 2), (11755, 2)])

/-- Fully split scalar CSR row 135594, above 125243. -/
theorem row_135594 : ordinaryPi (FullData.A.row (135594 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 125243) := ⟨Elkies28.K28R058.datum146.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135594 : Fin 149155) 125243
    Elkies28.K28R058.datum146.translatedRoot Elkies28.K28R058.datum147.translatedRoot Elkies28.K28R058.datum148.translatedRoot
    Elkies28.K28R058.datum146.exponent Elkies28.K28R058.datum147.exponent Elkies28.K28R058.datum148.exponent
    Elkies28.K28R058.datum146.root Elkies28.K28R058.datum147.root Elkies28.K28R058.datum148.root
    11763 11764 11765
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum146 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum146 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum146 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11763, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum147 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum147 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum147 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11764, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum148 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum148 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum148 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11765, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135594) =
      [(11763, 2), (11764, 2), (11765, 2)])

/-- Fully split scalar CSR row 135595, above 125299. -/
theorem row_135595 : ordinaryPi (FullData.A.row (135595 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 125299) := ⟨Elkies28.K28R058.datum151.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135595 : Fin 149155) 125299
    Elkies28.K28R058.datum151.translatedRoot Elkies28.K28R058.datum152.translatedRoot Elkies28.K28R058.datum153.translatedRoot
    Elkies28.K28R058.datum151.exponent Elkies28.K28R058.datum152.exponent Elkies28.K28R058.datum153.exponent
    Elkies28.K28R058.datum151.root Elkies28.K28R058.datum152.root Elkies28.K28R058.datum153.root
    11768 11769 11770
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum151 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum151 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum151 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11768, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum152 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum152 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum152 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11769, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum153 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum153 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum153 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11770, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135595) =
      [(11768, 2), (11769, 2), (11770, 2)])

/-- Fully split scalar CSR row 135596, above 125311. -/
theorem row_135596 : ordinaryPi (FullData.A.row (135596 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 125311) := ⟨Elkies28.K28R058.datum154.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135596 : Fin 149155) 125311
    Elkies28.K28R058.datum154.translatedRoot Elkies28.K28R058.datum155.translatedRoot Elkies28.K28R058.datum156.translatedRoot
    Elkies28.K28R058.datum154.exponent Elkies28.K28R058.datum155.exponent Elkies28.K28R058.datum156.exponent
    Elkies28.K28R058.datum154.root Elkies28.K28R058.datum155.root Elkies28.K28R058.datum156.root
    11771 11772 11773
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum154 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum154 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum154 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11771, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum155 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum155 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum155 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11772, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum156 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum156 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum156 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11773, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135596) =
      [(11771, 2), (11772, 2), (11773, 2)])

/-- Fully split scalar CSR row 135597, above 125383. -/
theorem row_135597 : ordinaryPi (FullData.A.row (135597 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 125383) := ⟨Elkies28.K28R058.datum160.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135597 : Fin 149155) 125383
    Elkies28.K28R058.datum160.translatedRoot Elkies28.K28R058.datum161.translatedRoot Elkies28.K28R058.datum162.translatedRoot
    Elkies28.K28R058.datum160.exponent Elkies28.K28R058.datum161.exponent Elkies28.K28R058.datum162.exponent
    Elkies28.K28R058.datum160.root Elkies28.K28R058.datum161.root Elkies28.K28R058.datum162.root
    11777 11778 11779
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum160 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum160 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum160 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11777, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum161 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum161 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum161 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11778, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum162 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum162 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum162 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11779, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135597) =
      [(11777, 2), (11778, 2), (11779, 2)])

/-- Fully split scalar CSR row 135598, above 125507. -/
theorem row_135598 : ordinaryPi (FullData.A.row (135598 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 125507) := ⟨Elkies28.K28R058.datum170.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135598 : Fin 149155) 125507
    Elkies28.K28R058.datum170.translatedRoot Elkies28.K28R058.datum171.translatedRoot Elkies28.K28R058.datum172.translatedRoot
    Elkies28.K28R058.datum170.exponent Elkies28.K28R058.datum171.exponent Elkies28.K28R058.datum172.exponent
    Elkies28.K28R058.datum170.root Elkies28.K28R058.datum171.root Elkies28.K28R058.datum172.root
    11787 11788 11789
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum170 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum170 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum170 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11787, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum171 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum171 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum171 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11788, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum172 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum172 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum172 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11789, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135598) =
      [(11787, 2), (11788, 2), (11789, 2)])

/-- Fully split scalar CSR row 135599, above 125509. -/
theorem row_135599 : ordinaryPi (FullData.A.row (135599 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 125509) := ⟨Elkies28.K28R058.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135599 : Fin 149155) 125509
    Elkies28.K28R058.datum173.translatedRoot Elkies28.K28R058.datum174.translatedRoot Elkies28.K28R058.datum175.translatedRoot
    Elkies28.K28R058.datum173.exponent Elkies28.K28R058.datum174.exponent Elkies28.K28R058.datum175.exponent
    Elkies28.K28R058.datum173.root Elkies28.K28R058.datum174.root Elkies28.K28R058.datum175.root
    11790 11791 11792
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum173 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum173 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum173 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11790, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum174 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum174 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum174 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11791, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum175 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum175 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum175 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11792, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135599) =
      [(11790, 2), (11791, 2), (11792, 2)])

/-- Fully split scalar CSR row 135600, above 125527. -/
theorem row_135600 : ordinaryPi (FullData.A.row (135600 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 125527) := ⟨Elkies28.K28R058.datum176.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135600 : Fin 149155) 125527
    Elkies28.K28R058.datum176.translatedRoot Elkies28.K28R058.datum177.translatedRoot Elkies28.K28R058.datum178.translatedRoot
    Elkies28.K28R058.datum176.exponent Elkies28.K28R058.datum177.exponent Elkies28.K28R058.datum178.exponent
    Elkies28.K28R058.datum176.root Elkies28.K28R058.datum177.root Elkies28.K28R058.datum178.root
    11793 11794 11795
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum176 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum176 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum176 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11793, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum177 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum177 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum177 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11794, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum178 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum178 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum178 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11795, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135600) =
      [(11793, 2), (11794, 2), (11795, 2)])

/-- Fully split scalar CSR row 135601, above 125597. -/
theorem row_135601 : ordinaryPi (FullData.A.row (135601 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 125597) := ⟨Elkies28.K28R058.datum179.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135601 : Fin 149155) 125597
    Elkies28.K28R058.datum179.translatedRoot Elkies28.K28R058.datum180.translatedRoot Elkies28.K28R058.datum181.translatedRoot
    Elkies28.K28R058.datum179.exponent Elkies28.K28R058.datum180.exponent Elkies28.K28R058.datum181.exponent
    Elkies28.K28R058.datum179.root Elkies28.K28R058.datum180.root Elkies28.K28R058.datum181.root
    11796 11797 11798
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum179 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum179 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum179 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11796, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum180 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum180 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum180 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11797, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum181 ∈ Elkies28.K28C058.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum181 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum181 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11798, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135601) =
      [(11796, 2), (11797, 2), (11798, 2)])

/-- Fully split scalar CSR row 135602, above 125743. -/
theorem row_135602 : ordinaryPi (FullData.A.row (135602 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 125743) := ⟨Elkies28.K28R058.datum192.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135602 : Fin 149155) 125743
    Elkies28.K28R058.datum192.translatedRoot Elkies28.K28R058.datum193.translatedRoot Elkies28.K28R058.datum194.translatedRoot
    Elkies28.K28R058.datum192.exponent Elkies28.K28R058.datum193.exponent Elkies28.K28R058.datum194.exponent
    Elkies28.K28R058.datum192.root Elkies28.K28R058.datum193.root Elkies28.K28R058.datum194.root
    11809 11810 11811
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum192 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum192 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum192 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11809, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum193 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum193 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum193 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11810, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum194 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum194 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum194 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11811, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135602) =
      [(11809, 2), (11810, 2), (11811, 2)])

/-- Fully split scalar CSR row 135603, above 125899. -/
theorem row_135603 : ordinaryPi (FullData.A.row (135603 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 125899) := ⟨Elkies28.K28R059.datum002.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135603 : Fin 149155) 125899
    Elkies28.K28R059.datum002.translatedRoot Elkies28.K28R059.datum003.translatedRoot Elkies28.K28R059.datum004.translatedRoot
    Elkies28.K28R059.datum002.exponent Elkies28.K28R059.datum003.exponent Elkies28.K28R059.datum004.exponent
    Elkies28.K28R059.datum002.root Elkies28.K28R059.datum003.root Elkies28.K28R059.datum004.root
    11819 11820 11821
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum002 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum002 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum002 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11819, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum003 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum003 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum003 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11820, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum004 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum004 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum004 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11821, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135603) =
      [(11819, 2), (11820, 2), (11821, 2)])

/-- Fully split scalar CSR row 135604, above 125921. -/
theorem row_135604 : ordinaryPi (FullData.A.row (135604 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 125921) := ⟨Elkies28.K28R059.datum005.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135604 : Fin 149155) 125921
    Elkies28.K28R059.datum005.translatedRoot Elkies28.K28R059.datum006.translatedRoot Elkies28.K28R059.datum007.translatedRoot
    Elkies28.K28R059.datum005.exponent Elkies28.K28R059.datum006.exponent Elkies28.K28R059.datum007.exponent
    Elkies28.K28R059.datum005.root Elkies28.K28R059.datum006.root Elkies28.K28R059.datum007.root
    11822 11823 11824
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum005 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum005 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum005 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11822, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum006 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum006 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum006 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11823, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum007 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum007 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum007 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11824, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135604) =
      [(11822, 2), (11823, 2), (11824, 2)])

/-- Fully split scalar CSR row 135605, above 126001. -/
theorem row_135605 : ordinaryPi (FullData.A.row (135605 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 126001) := ⟨Elkies28.K28R059.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135605 : Fin 149155) 126001
    Elkies28.K28R059.datum009.translatedRoot Elkies28.K28R059.datum010.translatedRoot Elkies28.K28R059.datum011.translatedRoot
    Elkies28.K28R059.datum009.exponent Elkies28.K28R059.datum010.exponent Elkies28.K28R059.datum011.exponent
    Elkies28.K28R059.datum009.root Elkies28.K28R059.datum010.root Elkies28.K28R059.datum011.root
    11826 11827 11828
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum009 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum009 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum009 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11826, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum010 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum010 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum010 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11827, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum011 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum011 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum011 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11828, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135605) =
      [(11826, 2), (11827, 2), (11828, 2)])

/-- Fully split scalar CSR row 135606, above 126067. -/
theorem row_135606 : ordinaryPi (FullData.A.row (135606 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 126067) := ⟨Elkies28.K28R059.datum017.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135606 : Fin 149155) 126067
    Elkies28.K28R059.datum017.translatedRoot Elkies28.K28R059.datum018.translatedRoot Elkies28.K28R059.datum019.translatedRoot
    Elkies28.K28R059.datum017.exponent Elkies28.K28R059.datum018.exponent Elkies28.K28R059.datum019.exponent
    Elkies28.K28R059.datum017.root Elkies28.K28R059.datum018.root Elkies28.K28R059.datum019.root
    11834 11835 11836
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum017 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum017 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum017 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11834, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum018 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum018 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum018 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11835, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum019 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum019 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum019 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11836, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135606) =
      [(11834, 2), (11835, 2), (11836, 2)])

/-- Fully split scalar CSR row 135607, above 126079. -/
theorem row_135607 : ordinaryPi (FullData.A.row (135607 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 126079) := ⟨Elkies28.K28R059.datum020.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135607 : Fin 149155) 126079
    Elkies28.K28R059.datum020.translatedRoot Elkies28.K28R059.datum021.translatedRoot Elkies28.K28R059.datum022.translatedRoot
    Elkies28.K28R059.datum020.exponent Elkies28.K28R059.datum021.exponent Elkies28.K28R059.datum022.exponent
    Elkies28.K28R059.datum020.root Elkies28.K28R059.datum021.root Elkies28.K28R059.datum022.root
    11837 11838 11839
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum020 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum020 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum020 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11837, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum021 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum021 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum021 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11838, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum022 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum022 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum022 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11839, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135607) =
      [(11837, 2), (11838, 2), (11839, 2)])

/-- Fully split scalar CSR row 135608, above 126107. -/
theorem row_135608 : ordinaryPi (FullData.A.row (135608 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 126107) := ⟨Elkies28.K28R059.datum023.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135608 : Fin 149155) 126107
    Elkies28.K28R059.datum023.translatedRoot Elkies28.K28R059.datum024.translatedRoot Elkies28.K28R059.datum025.translatedRoot
    Elkies28.K28R059.datum023.exponent Elkies28.K28R059.datum024.exponent Elkies28.K28R059.datum025.exponent
    Elkies28.K28R059.datum023.root Elkies28.K28R059.datum024.root Elkies28.K28R059.datum025.root
    11840 11841 11842
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum023 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum023 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum023 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11840, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum024 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum024 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum024 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11841, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum025 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum025 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum025 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11842, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135608) =
      [(11840, 2), (11841, 2), (11842, 2)])

/-- Fully split scalar CSR row 135609, above 126173. -/
theorem row_135609 : ordinaryPi (FullData.A.row (135609 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 126173) := ⟨Elkies28.K28R059.datum029.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135609 : Fin 149155) 126173
    Elkies28.K28R059.datum029.translatedRoot Elkies28.K28R059.datum030.translatedRoot Elkies28.K28R059.datum031.translatedRoot
    Elkies28.K28R059.datum029.exponent Elkies28.K28R059.datum030.exponent Elkies28.K28R059.datum031.exponent
    Elkies28.K28R059.datum029.root Elkies28.K28R059.datum030.root Elkies28.K28R059.datum031.root
    11846 11847 11848
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum029 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum029 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum029 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11846, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum030 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum030 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum030 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11847, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum031 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum031 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum031 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11848, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135609) =
      [(11846, 2), (11847, 2), (11848, 2)])

/-- Fully split scalar CSR row 135610, above 126223. -/
theorem row_135610 : ordinaryPi (FullData.A.row (135610 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 126223) := ⟨Elkies28.K28R059.datum034.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135610 : Fin 149155) 126223
    Elkies28.K28R059.datum034.translatedRoot Elkies28.K28R059.datum035.translatedRoot Elkies28.K28R059.datum036.translatedRoot
    Elkies28.K28R059.datum034.exponent Elkies28.K28R059.datum035.exponent Elkies28.K28R059.datum036.exponent
    Elkies28.K28R059.datum034.root Elkies28.K28R059.datum035.root Elkies28.K28R059.datum036.root
    11851 11852 11853
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum034 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum034 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum034 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11851, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum035 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum035 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum035 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11852, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum036 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum036 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum036 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11853, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135610) =
      [(11851, 2), (11852, 2), (11853, 2)])

/-- Fully split scalar CSR row 135611, above 126227. -/
theorem row_135611 : ordinaryPi (FullData.A.row (135611 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 126227) := ⟨Elkies28.K28R059.datum037.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135611 : Fin 149155) 126227
    Elkies28.K28R059.datum037.translatedRoot Elkies28.K28R059.datum038.translatedRoot Elkies28.K28R059.datum039.translatedRoot
    Elkies28.K28R059.datum037.exponent Elkies28.K28R059.datum038.exponent Elkies28.K28R059.datum039.exponent
    Elkies28.K28R059.datum037.root Elkies28.K28R059.datum038.root Elkies28.K28R059.datum039.root
    11854 11855 11856
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum037 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum037 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum037 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11854, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum038 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum038 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum038 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11855, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum039 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum039 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum039 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11856, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135611) =
      [(11854, 2), (11855, 2), (11856, 2)])

/-- Fully split scalar CSR row 135612, above 126241. -/
theorem row_135612 : ordinaryPi (FullData.A.row (135612 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 126241) := ⟨Elkies28.K28R059.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135612 : Fin 149155) 126241
    Elkies28.K28R059.datum041.translatedRoot Elkies28.K28R059.datum042.translatedRoot Elkies28.K28R059.datum043.translatedRoot
    Elkies28.K28R059.datum041.exponent Elkies28.K28R059.datum042.exponent Elkies28.K28R059.datum043.exponent
    Elkies28.K28R059.datum041.root Elkies28.K28R059.datum042.root Elkies28.K28R059.datum043.root
    11858 11859 11860
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum041 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum041 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum041 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum042 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum042 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum042 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11859, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum043 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum043 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum043 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11860, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135612) =
      [(11858, 2), (11859, 2), (11860, 2)])

/-- Fully split scalar CSR row 135613, above 126341. -/
theorem row_135613 : ordinaryPi (FullData.A.row (135613 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 126341) := ⟨Elkies28.K28R059.datum050.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135613 : Fin 149155) 126341
    Elkies28.K28R059.datum050.translatedRoot Elkies28.K28R059.datum051.translatedRoot Elkies28.K28R059.datum052.translatedRoot
    Elkies28.K28R059.datum050.exponent Elkies28.K28R059.datum051.exponent Elkies28.K28R059.datum052.exponent
    Elkies28.K28R059.datum050.root Elkies28.K28R059.datum051.root Elkies28.K28R059.datum052.root
    11867 11868 11869
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum050 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum050 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum050 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11867, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum051 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum051 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum051 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11868, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum052 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum052 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum052 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11869, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135613) =
      [(11867, 2), (11868, 2), (11869, 2)])

/-- Fully split scalar CSR row 135614, above 126461. -/
theorem row_135614 : ordinaryPi (FullData.A.row (135614 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 126461) := ⟨Elkies28.K28R059.datum059.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135614 : Fin 149155) 126461
    Elkies28.K28R059.datum059.translatedRoot Elkies28.K28R059.datum060.translatedRoot Elkies28.K28R059.datum061.translatedRoot
    Elkies28.K28R059.datum059.exponent Elkies28.K28R059.datum060.exponent Elkies28.K28R059.datum061.exponent
    Elkies28.K28R059.datum059.root Elkies28.K28R059.datum060.root Elkies28.K28R059.datum061.root
    11876 11877 11878
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum059 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum059 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum059 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11876, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum060 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum060 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum060 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11877, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum061 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum061 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum061 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11878, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135614) =
      [(11876, 2), (11877, 2), (11878, 2)])

/-- Fully split scalar CSR row 135615, above 126473. -/
theorem row_135615 : ordinaryPi (FullData.A.row (135615 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 126473) := ⟨Elkies28.K28R059.datum062.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135615 : Fin 149155) 126473
    Elkies28.K28R059.datum062.translatedRoot Elkies28.K28R059.datum063.translatedRoot Elkies28.K28R059.datum064.translatedRoot
    Elkies28.K28R059.datum062.exponent Elkies28.K28R059.datum063.exponent Elkies28.K28R059.datum064.exponent
    Elkies28.K28R059.datum062.root Elkies28.K28R059.datum063.root Elkies28.K28R059.datum064.root
    11879 11880 11881
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum062 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum062 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum062 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11879, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum063 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum063 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum063 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11880, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum064 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum064 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum064 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11881, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135615) =
      [(11879, 2), (11880, 2), (11881, 2)])

/-- Fully split scalar CSR row 135616, above 126487. -/
theorem row_135616 : ordinaryPi (FullData.A.row (135616 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 126487) := ⟨Elkies28.K28R059.datum065.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135616 : Fin 149155) 126487
    Elkies28.K28R059.datum065.translatedRoot Elkies28.K28R059.datum066.translatedRoot Elkies28.K28R059.datum067.translatedRoot
    Elkies28.K28R059.datum065.exponent Elkies28.K28R059.datum066.exponent Elkies28.K28R059.datum067.exponent
    Elkies28.K28R059.datum065.root Elkies28.K28R059.datum066.root Elkies28.K28R059.datum067.root
    11882 11883 11884
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum065 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum065 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum065 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11882, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum066 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum066 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum066 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11883, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum067 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum067 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum067 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11884, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135616) =
      [(11882, 2), (11883, 2), (11884, 2)])

/-- Fully split scalar CSR row 135617, above 126703. -/
theorem row_135617 : ordinaryPi (FullData.A.row (135617 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 126703) := ⟨Elkies28.K28R059.datum078.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135617 : Fin 149155) 126703
    Elkies28.K28R059.datum078.translatedRoot Elkies28.K28R059.datum079.translatedRoot Elkies28.K28R059.datum080.translatedRoot
    Elkies28.K28R059.datum078.exponent Elkies28.K28R059.datum079.exponent Elkies28.K28R059.datum080.exponent
    Elkies28.K28R059.datum078.root Elkies28.K28R059.datum079.root Elkies28.K28R059.datum080.root
    11895 11896 11897
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum078 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum078 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum078 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11895, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum079 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum079 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum079 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11896, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum080 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum080 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum080 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11897, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135617) =
      [(11895, 2), (11896, 2), (11897, 2)])

/-- Fully split scalar CSR row 135618, above 126719. -/
theorem row_135618 : ordinaryPi (FullData.A.row (135618 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 126719) := ⟨Elkies28.K28R059.datum082.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135618 : Fin 149155) 126719
    Elkies28.K28R059.datum082.translatedRoot Elkies28.K28R059.datum083.translatedRoot Elkies28.K28R059.datum084.translatedRoot
    Elkies28.K28R059.datum082.exponent Elkies28.K28R059.datum083.exponent Elkies28.K28R059.datum084.exponent
    Elkies28.K28R059.datum082.root Elkies28.K28R059.datum083.root Elkies28.K28R059.datum084.root
    11899 11900 11901
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum082 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum082 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum082 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11899, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum083 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum083 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum083 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11900, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum084 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum084 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum084 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11901, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135618) =
      [(11899, 2), (11900, 2), (11901, 2)])

/-- Fully split scalar CSR row 135619, above 126913. -/
theorem row_135619 : ordinaryPi (FullData.A.row (135619 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 126913) := ⟨Elkies28.K28R059.datum094.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135619 : Fin 149155) 126913
    Elkies28.K28R059.datum094.translatedRoot Elkies28.K28R059.datum095.translatedRoot Elkies28.K28R059.datum096.translatedRoot
    Elkies28.K28R059.datum094.exponent Elkies28.K28R059.datum095.exponent Elkies28.K28R059.datum096.exponent
    Elkies28.K28R059.datum094.root Elkies28.K28R059.datum095.root Elkies28.K28R059.datum096.root
    11911 11912 11913
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum094 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum094 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum094 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11911, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum095 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum095 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum095 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11912, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum096 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum096 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum096 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11913, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135619) =
      [(11911, 2), (11912, 2), (11913, 2)])

/-- Fully split scalar CSR row 135620, above 126989. -/
theorem row_135620 : ordinaryPi (FullData.A.row (135620 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 126989) := ⟨Elkies28.K28R059.datum100.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135620 : Fin 149155) 126989
    Elkies28.K28R059.datum100.translatedRoot Elkies28.K28R059.datum101.translatedRoot Elkies28.K28R059.datum102.translatedRoot
    Elkies28.K28R059.datum100.exponent Elkies28.K28R059.datum101.exponent Elkies28.K28R059.datum102.exponent
    Elkies28.K28R059.datum100.root Elkies28.K28R059.datum101.root Elkies28.K28R059.datum102.root
    11917 11918 11919
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum100 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum100 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum100 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11917, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum101 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum101 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum101 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11918, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum102 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum102 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum102 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11919, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135620) =
      [(11917, 2), (11918, 2), (11919, 2)])

/-- Fully split scalar CSR row 135621, above 127031. -/
theorem row_135621 : ordinaryPi (FullData.A.row (135621 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 127031) := ⟨Elkies28.K28R059.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135621 : Fin 149155) 127031
    Elkies28.K28R059.datum103.translatedRoot Elkies28.K28R059.datum104.translatedRoot Elkies28.K28R059.datum105.translatedRoot
    Elkies28.K28R059.datum103.exponent Elkies28.K28R059.datum104.exponent Elkies28.K28R059.datum105.exponent
    Elkies28.K28R059.datum103.root Elkies28.K28R059.datum104.root Elkies28.K28R059.datum105.root
    11920 11921 11922
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum103 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum103 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum103 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11920, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum104 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum104 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum104 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11921, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum105 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum105 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum105 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11922, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135621) =
      [(11920, 2), (11921, 2), (11922, 2)])

/-- Fully split scalar CSR row 135622, above 127123. -/
theorem row_135622 : ordinaryPi (FullData.A.row (135622 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 127123) := ⟨Elkies28.K28R059.datum110.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135622 : Fin 149155) 127123
    Elkies28.K28R059.datum110.translatedRoot Elkies28.K28R059.datum111.translatedRoot Elkies28.K28R059.datum112.translatedRoot
    Elkies28.K28R059.datum110.exponent Elkies28.K28R059.datum111.exponent Elkies28.K28R059.datum112.exponent
    Elkies28.K28R059.datum110.root Elkies28.K28R059.datum111.root Elkies28.K28R059.datum112.root
    11927 11928 11929
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum110 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum110 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum110 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11927, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum111 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum111 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum111 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11928, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum112 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum112 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum112 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11929, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135622) =
      [(11927, 2), (11928, 2), (11929, 2)])

/-- Fully split scalar CSR row 135623, above 127163. -/
theorem row_135623 : ordinaryPi (FullData.A.row (135623 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 127163) := ⟨Elkies28.K28R059.datum115.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135623 : Fin 149155) 127163
    Elkies28.K28R059.datum115.translatedRoot Elkies28.K28R059.datum116.translatedRoot Elkies28.K28R059.datum117.translatedRoot
    Elkies28.K28R059.datum115.exponent Elkies28.K28R059.datum116.exponent Elkies28.K28R059.datum117.exponent
    Elkies28.K28R059.datum115.root Elkies28.K28R059.datum116.root Elkies28.K28R059.datum117.root
    11932 11933 11934
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum115 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum115 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum115 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11932, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum116 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum116 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum116 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11933, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum117 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum117 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum117 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11934, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135623) =
      [(11932, 2), (11933, 2), (11934, 2)])

/-- Fully split scalar CSR row 135624, above 127271. -/
theorem row_135624 : ordinaryPi (FullData.A.row (135624 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 127271) := ⟨Elkies28.K28R059.datum122.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135624 : Fin 149155) 127271
    Elkies28.K28R059.datum122.translatedRoot Elkies28.K28R059.datum123.translatedRoot Elkies28.K28R059.datum124.translatedRoot
    Elkies28.K28R059.datum122.exponent Elkies28.K28R059.datum123.exponent Elkies28.K28R059.datum124.exponent
    Elkies28.K28R059.datum122.root Elkies28.K28R059.datum123.root Elkies28.K28R059.datum124.root
    11939 11940 11941
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum122 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum122 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum122 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11939, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum123 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum123 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum123 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11940, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum124 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum124 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum124 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11941, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135624) =
      [(11939, 2), (11940, 2), (11941, 2)])

/-- Fully split scalar CSR row 135625, above 127277. -/
theorem row_135625 : ordinaryPi (FullData.A.row (135625 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 127277) := ⟨Elkies28.K28R059.datum125.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135625 : Fin 149155) 127277
    Elkies28.K28R059.datum125.translatedRoot Elkies28.K28R059.datum126.translatedRoot Elkies28.K28R059.datum127.translatedRoot
    Elkies28.K28R059.datum125.exponent Elkies28.K28R059.datum126.exponent Elkies28.K28R059.datum127.exponent
    Elkies28.K28R059.datum125.root Elkies28.K28R059.datum126.root Elkies28.K28R059.datum127.root
    11942 11943 11944
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum125 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum125 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum125 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11942, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum126 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum126 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum126 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11943, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum127 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum127 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum127 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11944, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135625) =
      [(11942, 2), (11943, 2), (11944, 2)])

/-- Fully split scalar CSR row 135626, above 127297. -/
theorem row_135626 : ordinaryPi (FullData.A.row (135626 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 127297) := ⟨Elkies28.K28R059.datum129.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135626 : Fin 149155) 127297
    Elkies28.K28R059.datum129.translatedRoot Elkies28.K28R059.datum130.translatedRoot Elkies28.K28R059.datum131.translatedRoot
    Elkies28.K28R059.datum129.exponent Elkies28.K28R059.datum130.exponent Elkies28.K28R059.datum131.exponent
    Elkies28.K28R059.datum129.root Elkies28.K28R059.datum130.root Elkies28.K28R059.datum131.root
    11946 11947 11948
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum129 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum129 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum129 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11946, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum130 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum130 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum130 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11947, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum131 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum131 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum131 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11948, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135626) =
      [(11946, 2), (11947, 2), (11948, 2)])

/-- Fully split scalar CSR row 135627, above 127301. -/
theorem row_135627 : ordinaryPi (FullData.A.row (135627 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 127301) := ⟨Elkies28.K28R059.datum132.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135627 : Fin 149155) 127301
    Elkies28.K28R059.datum132.translatedRoot Elkies28.K28R059.datum133.translatedRoot Elkies28.K28R059.datum134.translatedRoot
    Elkies28.K28R059.datum132.exponent Elkies28.K28R059.datum133.exponent Elkies28.K28R059.datum134.exponent
    Elkies28.K28R059.datum132.root Elkies28.K28R059.datum133.root Elkies28.K28R059.datum134.root
    11949 11950 11951
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum132 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum132 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum132 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11949, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum133 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum133 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum133 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11950, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum134 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum134 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum134 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11951, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135627) =
      [(11949, 2), (11950, 2), (11951, 2)])

/-- Fully split scalar CSR row 135628, above 127403. -/
theorem row_135628 : ordinaryPi (FullData.A.row (135628 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 127403) := ⟨Elkies28.K28R059.datum139.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135628 : Fin 149155) 127403
    Elkies28.K28R059.datum139.translatedRoot Elkies28.K28R059.datum140.translatedRoot Elkies28.K28R059.datum141.translatedRoot
    Elkies28.K28R059.datum139.exponent Elkies28.K28R059.datum140.exponent Elkies28.K28R059.datum141.exponent
    Elkies28.K28R059.datum139.root Elkies28.K28R059.datum140.root Elkies28.K28R059.datum141.root
    11956 11957 11958
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum139 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum139 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum139 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11956, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum140 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum140 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum140 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11957, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum141 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum141 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum141 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11958, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135628) =
      [(11956, 2), (11957, 2), (11958, 2)])

/-- Fully split scalar CSR row 135629, above 127447. -/
theorem row_135629 : ordinaryPi (FullData.A.row (135629 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 127447) := ⟨Elkies28.K28R059.datum143.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135629 : Fin 149155) 127447
    Elkies28.K28R059.datum143.translatedRoot Elkies28.K28R059.datum144.translatedRoot Elkies28.K28R059.datum145.translatedRoot
    Elkies28.K28R059.datum143.exponent Elkies28.K28R059.datum144.exponent Elkies28.K28R059.datum145.exponent
    Elkies28.K28R059.datum143.root Elkies28.K28R059.datum144.root Elkies28.K28R059.datum145.root
    11960 11961 11962
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum143 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum143 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum143 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11960, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum144 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum144 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum144 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11961, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum145 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum145 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum145 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11962, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135629) =
      [(11960, 2), (11961, 2), (11962, 2)])

/-- Fully split scalar CSR row 135630, above 127453. -/
theorem row_135630 : ordinaryPi (FullData.A.row (135630 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 127453) := ⟨Elkies28.K28R059.datum146.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135630 : Fin 149155) 127453
    Elkies28.K28R059.datum146.translatedRoot Elkies28.K28R059.datum147.translatedRoot Elkies28.K28R059.datum148.translatedRoot
    Elkies28.K28R059.datum146.exponent Elkies28.K28R059.datum147.exponent Elkies28.K28R059.datum148.exponent
    Elkies28.K28R059.datum146.root Elkies28.K28R059.datum147.root Elkies28.K28R059.datum148.root
    11963 11964 11965
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum146 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum146 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum146 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11963, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum147 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum147 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum147 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11964, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum148 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum148 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum148 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11965, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135630) =
      [(11963, 2), (11964, 2), (11965, 2)])

/-- Fully split scalar CSR row 135631, above 127529. -/
theorem row_135631 : ordinaryPi (FullData.A.row (135631 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 127529) := ⟨Elkies28.K28R059.datum153.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135631 : Fin 149155) 127529
    Elkies28.K28R059.datum153.translatedRoot Elkies28.K28R059.datum154.translatedRoot Elkies28.K28R059.datum155.translatedRoot
    Elkies28.K28R059.datum153.exponent Elkies28.K28R059.datum154.exponent Elkies28.K28R059.datum155.exponent
    Elkies28.K28R059.datum153.root Elkies28.K28R059.datum154.root Elkies28.K28R059.datum155.root
    11970 11971 11972
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum153 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum153 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum153 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11970, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum154 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum154 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum154 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11971, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum155 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum155 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum155 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11972, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135631) =
      [(11970, 2), (11971, 2), (11972, 2)])

/-- Fully split scalar CSR row 135632, above 127607. -/
theorem row_135632 : ordinaryPi (FullData.A.row (135632 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 127607) := ⟨Elkies28.K28R059.datum161.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135632 : Fin 149155) 127607
    Elkies28.K28R059.datum161.translatedRoot Elkies28.K28R059.datum162.translatedRoot Elkies28.K28R059.datum163.translatedRoot
    Elkies28.K28R059.datum161.exponent Elkies28.K28R059.datum162.exponent Elkies28.K28R059.datum163.exponent
    Elkies28.K28R059.datum161.root Elkies28.K28R059.datum162.root Elkies28.K28R059.datum163.root
    11978 11979 11980
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum161 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum161 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum161 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11978, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum162 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum162 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum162 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11979, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum163 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum163 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum163 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11980, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135632) =
      [(11978, 2), (11979, 2), (11980, 2)])

/-- Fully split scalar CSR row 135633, above 127679. -/
theorem row_135633 : ordinaryPi (FullData.A.row (135633 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 127679) := ⟨Elkies28.K28R059.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135633 : Fin 149155) 127679
    Elkies28.K28R059.datum168.translatedRoot Elkies28.K28R059.datum169.translatedRoot Elkies28.K28R059.datum170.translatedRoot
    Elkies28.K28R059.datum168.exponent Elkies28.K28R059.datum169.exponent Elkies28.K28R059.datum170.exponent
    Elkies28.K28R059.datum168.root Elkies28.K28R059.datum169.root Elkies28.K28R059.datum170.root
    11985 11986 11987
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum168 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum168 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum168 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11985, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum169 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum169 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum169 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11986, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum170 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum170 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum170 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11987, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135633) =
      [(11985, 2), (11986, 2), (11987, 2)])

/-- Fully split scalar CSR row 135634, above 127843. -/
theorem row_135634 : ordinaryPi (FullData.A.row (135634 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 127843) := ⟨Elkies28.K28R059.datum180.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135634 : Fin 149155) 127843
    Elkies28.K28R059.datum180.translatedRoot Elkies28.K28R059.datum181.translatedRoot Elkies28.K28R059.datum182.translatedRoot
    Elkies28.K28R059.datum180.exponent Elkies28.K28R059.datum181.exponent Elkies28.K28R059.datum182.exponent
    Elkies28.K28R059.datum180.root Elkies28.K28R059.datum181.root Elkies28.K28R059.datum182.root
    11997 11998 11999
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum180 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum180 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum180 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11997, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum181 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum181 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum181 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11998, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum182 ∈ Elkies28.K28C059.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum182 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum182 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11999, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135634) =
      [(11997, 2), (11998, 2), (11999, 2)])

/-- Fully split scalar CSR row 135635, above 127849. -/
theorem row_135635 : ordinaryPi (FullData.A.row (135635 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 127849) := ⟨Elkies28.K28R059.datum183.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135635 : Fin 149155) 127849
    Elkies28.K28R059.datum183.translatedRoot Elkies28.K28R059.datum184.translatedRoot Elkies28.K28R059.datum185.translatedRoot
    Elkies28.K28R059.datum183.exponent Elkies28.K28R059.datum184.exponent Elkies28.K28R059.datum185.exponent
    Elkies28.K28R059.datum183.root Elkies28.K28R059.datum184.root Elkies28.K28R059.datum185.root
    12000 12001 12002
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum183 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum183 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum183 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12000, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum184 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum184 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum184 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12001, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum185 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum185 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum185 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R059.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12002, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135635) =
      [(12000, 2), (12001, 2), (12002, 2)])

/-- Fully split scalar CSR row 135636, above 128153. -/
theorem row_135636 : ordinaryPi (FullData.A.row (135636 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 128153) := ⟨Elkies28.K28R060.datum003.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135636 : Fin 149155) 128153
    Elkies28.K28R060.datum003.translatedRoot Elkies28.K28R060.datum004.translatedRoot Elkies28.K28R060.datum005.translatedRoot
    Elkies28.K28R060.datum003.exponent Elkies28.K28R060.datum004.exponent Elkies28.K28R060.datum005.exponent
    Elkies28.K28R060.datum003.root Elkies28.K28R060.datum004.root Elkies28.K28R060.datum005.root
    12020 12021 12022
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum003 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum003 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum003 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12020, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum004 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum004 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum004 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12021, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum005 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum005 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum005 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12022, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135636) =
      [(12020, 2), (12021, 2), (12022, 2)])

/-- Fully split scalar CSR row 135637, above 128237. -/
theorem row_135637 : ordinaryPi (FullData.A.row (135637 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 128237) := ⟨Elkies28.K28R060.datum011.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135637 : Fin 149155) 128237
    Elkies28.K28R060.datum011.translatedRoot Elkies28.K28R060.datum012.translatedRoot Elkies28.K28R060.datum013.translatedRoot
    Elkies28.K28R060.datum011.exponent Elkies28.K28R060.datum012.exponent Elkies28.K28R060.datum013.exponent
    Elkies28.K28R060.datum011.root Elkies28.K28R060.datum012.root Elkies28.K28R060.datum013.root
    12028 12029 12030
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum011 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum011 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum011 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12028, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum012 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum012 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum012 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12029, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum013 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum013 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum013 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12030, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135637) =
      [(12028, 2), (12029, 2), (12030, 2)])

/-- Fully split scalar CSR row 135638, above 128311. -/
theorem row_135638 : ordinaryPi (FullData.A.row (135638 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 128311) := ⟨Elkies28.K28R060.datum015.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135638 : Fin 149155) 128311
    Elkies28.K28R060.datum015.translatedRoot Elkies28.K28R060.datum016.translatedRoot Elkies28.K28R060.datum017.translatedRoot
    Elkies28.K28R060.datum015.exponent Elkies28.K28R060.datum016.exponent Elkies28.K28R060.datum017.exponent
    Elkies28.K28R060.datum015.root Elkies28.K28R060.datum016.root Elkies28.K28R060.datum017.root
    12032 12033 12034
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum015 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum015 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum015 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12032, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum016 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum016 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum016 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum017 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum017 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum017 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12034, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135638) =
      [(12032, 2), (12033, 2), (12034, 2)])

/-- Fully split scalar CSR row 135639, above 128377. -/
theorem row_135639 : ordinaryPi (FullData.A.row (135639 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 128377) := ⟨Elkies28.K28R060.datum024.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135639 : Fin 149155) 128377
    Elkies28.K28R060.datum024.translatedRoot Elkies28.K28R060.datum025.translatedRoot Elkies28.K28R060.datum026.translatedRoot
    Elkies28.K28R060.datum024.exponent Elkies28.K28R060.datum025.exponent Elkies28.K28R060.datum026.exponent
    Elkies28.K28R060.datum024.root Elkies28.K28R060.datum025.root Elkies28.K28R060.datum026.root
    12041 12042 12043
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum024 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum024 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum024 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12041, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum025 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum025 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum025 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12042, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum026 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum026 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum026 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12043, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135639) =
      [(12041, 2), (12042, 2), (12043, 2)])

/-- Fully split scalar CSR row 135640, above 128461. -/
theorem row_135640 : ordinaryPi (FullData.A.row (135640 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 128461) := ⟨Elkies28.K28R060.datum032.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135640 : Fin 149155) 128461
    Elkies28.K28R060.datum032.translatedRoot Elkies28.K28R060.datum033.translatedRoot Elkies28.K28R060.datum034.translatedRoot
    Elkies28.K28R060.datum032.exponent Elkies28.K28R060.datum033.exponent Elkies28.K28R060.datum034.exponent
    Elkies28.K28R060.datum032.root Elkies28.K28R060.datum033.root Elkies28.K28R060.datum034.root
    12049 12050 12051
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum032 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum032 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum032 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12049, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum033 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum033 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum033 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12050, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum034 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum034 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum034 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12051, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135640) =
      [(12049, 2), (12050, 2), (12051, 2)])

/-- Fully split scalar CSR row 135641, above 128489. -/
theorem row_135641 : ordinaryPi (FullData.A.row (135641 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 128489) := ⟨Elkies28.K28R060.datum037.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135641 : Fin 149155) 128489
    Elkies28.K28R060.datum037.translatedRoot Elkies28.K28R060.datum038.translatedRoot Elkies28.K28R060.datum039.translatedRoot
    Elkies28.K28R060.datum037.exponent Elkies28.K28R060.datum038.exponent Elkies28.K28R060.datum039.exponent
    Elkies28.K28R060.datum037.root Elkies28.K28R060.datum038.root Elkies28.K28R060.datum039.root
    12054 12055 12056
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum037 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum037 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum037 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12054, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum038 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum038 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum038 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12055, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum039 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum039 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum039 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12056, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135641) =
      [(12054, 2), (12055, 2), (12056, 2)])

/-- Fully split scalar CSR row 135642, above 128521. -/
theorem row_135642 : ordinaryPi (FullData.A.row (135642 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 128521) := ⟨Elkies28.K28R060.datum040.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135642 : Fin 149155) 128521
    Elkies28.K28R060.datum040.translatedRoot Elkies28.K28R060.datum041.translatedRoot Elkies28.K28R060.datum042.translatedRoot
    Elkies28.K28R060.datum040.exponent Elkies28.K28R060.datum041.exponent Elkies28.K28R060.datum042.exponent
    Elkies28.K28R060.datum040.root Elkies28.K28R060.datum041.root Elkies28.K28R060.datum042.root
    12057 12058 12059
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum040 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum040 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum040 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12057, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum041 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum041 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum041 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12058, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum042 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum042 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum042 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12059, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135642) =
      [(12057, 2), (12058, 2), (12059, 2)])

/-- Fully split scalar CSR row 135643, above 128669. -/
theorem row_135643 : ordinaryPi (FullData.A.row (135643 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 128669) := ⟨Elkies28.K28R060.datum049.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135643 : Fin 149155) 128669
    Elkies28.K28R060.datum049.translatedRoot Elkies28.K28R060.datum050.translatedRoot Elkies28.K28R060.datum051.translatedRoot
    Elkies28.K28R060.datum049.exponent Elkies28.K28R060.datum050.exponent Elkies28.K28R060.datum051.exponent
    Elkies28.K28R060.datum049.root Elkies28.K28R060.datum050.root Elkies28.K28R060.datum051.root
    12066 12067 12068
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum049 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum049 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum049 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12066, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum050 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum050 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum050 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12067, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum051 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum051 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum051 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12068, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135643) =
      [(12066, 2), (12067, 2), (12068, 2)])

/-- Fully split scalar CSR row 135644, above 128693. -/
theorem row_135644 : ordinaryPi (FullData.A.row (135644 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 128693) := ⟨Elkies28.K28R060.datum053.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135644 : Fin 149155) 128693
    Elkies28.K28R060.datum053.translatedRoot Elkies28.K28R060.datum054.translatedRoot Elkies28.K28R060.datum055.translatedRoot
    Elkies28.K28R060.datum053.exponent Elkies28.K28R060.datum054.exponent Elkies28.K28R060.datum055.exponent
    Elkies28.K28R060.datum053.root Elkies28.K28R060.datum054.root Elkies28.K28R060.datum055.root
    12070 12071 12072
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum053 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum053 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum053 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum054 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum054 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum054 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12071, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum055 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum055 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum055 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12072, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135644) =
      [(12070, 2), (12071, 2), (12072, 2)])

/-- Fully split scalar CSR row 135645, above 128749. -/
theorem row_135645 : ordinaryPi (FullData.A.row (135645 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 128749) := ⟨Elkies28.K28R060.datum057.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135645 : Fin 149155) 128749
    Elkies28.K28R060.datum057.translatedRoot Elkies28.K28R060.datum058.translatedRoot Elkies28.K28R060.datum059.translatedRoot
    Elkies28.K28R060.datum057.exponent Elkies28.K28R060.datum058.exponent Elkies28.K28R060.datum059.exponent
    Elkies28.K28R060.datum057.root Elkies28.K28R060.datum058.root Elkies28.K28R060.datum059.root
    12074 12075 12076
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum057 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum057 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum057 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12074, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum058 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum058 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum058 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12075, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum059 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum059 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum059 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12076, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135645) =
      [(12074, 2), (12075, 2), (12076, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
