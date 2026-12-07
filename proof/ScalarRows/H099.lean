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
/-- Fully split scalar CSR row 143546, above 742201. -/
theorem row_143546 : ordinaryPi (FullData.A.row (143546 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 742201) := ⟨Elkies28.K28Z012.datum058.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143546 : Fin 149155) 742201
    Elkies28.K28Z012.datum058.translatedRoot Elkies28.K28Z012.datum059.translatedRoot Elkies28.K28Z012.datum060.translatedRoot
    Elkies28.K28Z012.datum058.exponent Elkies28.K28Z012.datum059.exponent Elkies28.K28Z012.datum060.exponent
    Elkies28.K28Z012.datum058.root Elkies28.K28Z012.datum059.root Elkies28.K28Z012.datum060.root
    59475 59476 59477
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum058 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum058 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum058 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59475, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum059 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum059 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum059 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59476, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum060 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum060 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum060 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59477, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143546) =
      [(59475, 2), (59476, 2), (59477, 2)])

/-- Fully split scalar CSR row 143547, above 742369. -/
theorem row_143547 : ordinaryPi (FullData.A.row (143547 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 742369) := ⟨Elkies28.K28Z012.datum070.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143547 : Fin 149155) 742369
    Elkies28.K28Z012.datum070.translatedRoot Elkies28.K28Z012.datum071.translatedRoot Elkies28.K28Z012.datum072.translatedRoot
    Elkies28.K28Z012.datum070.exponent Elkies28.K28Z012.datum071.exponent Elkies28.K28Z012.datum072.exponent
    Elkies28.K28Z012.datum070.root Elkies28.K28Z012.datum071.root Elkies28.K28Z012.datum072.root
    59487 59488 59489
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum070 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum070 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum070 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59487, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum071 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum071 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum071 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59488, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum072 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum072 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum072 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59489, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143547) =
      [(59487, 2), (59488, 2), (59489, 2)])

/-- Fully split scalar CSR row 143548, above 742409. -/
theorem row_143548 : ordinaryPi (FullData.A.row (143548 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 742409) := ⟨Elkies28.K28Z012.datum074.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143548 : Fin 149155) 742409
    Elkies28.K28Z012.datum074.translatedRoot Elkies28.K28Z012.datum075.translatedRoot Elkies28.K28Z012.datum076.translatedRoot
    Elkies28.K28Z012.datum074.exponent Elkies28.K28Z012.datum075.exponent Elkies28.K28Z012.datum076.exponent
    Elkies28.K28Z012.datum074.root Elkies28.K28Z012.datum075.root Elkies28.K28Z012.datum076.root
    59491 59492 59493
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum074 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum074 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum074 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59491, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum075 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum075 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum075 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59492, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum076 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum076 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum076 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59493, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143548) =
      [(59491, 2), (59492, 2), (59493, 2)])

/-- Fully split scalar CSR row 143549, above 742541. -/
theorem row_143549 : ordinaryPi (FullData.A.row (143549 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 742541) := ⟨Elkies28.K28Z012.datum080.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143549 : Fin 149155) 742541
    Elkies28.K28Z012.datum080.translatedRoot Elkies28.K28Z012.datum081.translatedRoot Elkies28.K28Z012.datum082.translatedRoot
    Elkies28.K28Z012.datum080.exponent Elkies28.K28Z012.datum081.exponent Elkies28.K28Z012.datum082.exponent
    Elkies28.K28Z012.datum080.root Elkies28.K28Z012.datum081.root Elkies28.K28Z012.datum082.root
    59497 59498 59499
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum080 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum080 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum080 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59497, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum081 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum081 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum081 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59498, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum082 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum082 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum082 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59499, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143549) =
      [(59497, 2), (59498, 2), (59499, 2)])

/-- Fully split scalar CSR row 143550, above 742619. -/
theorem row_143550 : ordinaryPi (FullData.A.row (143550 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 742619) := ⟨Elkies28.K28Z012.datum087.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143550 : Fin 149155) 742619
    Elkies28.K28Z012.datum087.translatedRoot Elkies28.K28Z012.datum088.translatedRoot Elkies28.K28Z012.datum089.translatedRoot
    Elkies28.K28Z012.datum087.exponent Elkies28.K28Z012.datum088.exponent Elkies28.K28Z012.datum089.exponent
    Elkies28.K28Z012.datum087.root Elkies28.K28Z012.datum088.root Elkies28.K28Z012.datum089.root
    59504 59505 59506
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum087 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum087 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum087 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59504, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum088 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum088 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum088 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59505, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum089 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum089 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum089 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59506, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143550) =
      [(59504, 2), (59505, 2), (59506, 2)])

/-- Fully split scalar CSR row 143551, above 742681. -/
theorem row_143551 : ordinaryPi (FullData.A.row (143551 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 742681) := ⟨Elkies28.K28Z012.datum090.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143551 : Fin 149155) 742681
    Elkies28.K28Z012.datum090.translatedRoot Elkies28.K28Z012.datum091.translatedRoot Elkies28.K28Z012.datum092.translatedRoot
    Elkies28.K28Z012.datum090.exponent Elkies28.K28Z012.datum091.exponent Elkies28.K28Z012.datum092.exponent
    Elkies28.K28Z012.datum090.root Elkies28.K28Z012.datum091.root Elkies28.K28Z012.datum092.root
    59507 59508 59509
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum090 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum090 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum090 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59507, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum091 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum091 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum091 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59508, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum092 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum092 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum092 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59509, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143551) =
      [(59507, 2), (59508, 2), (59509, 2)])

/-- Fully split scalar CSR row 143552, above 742711. -/
theorem row_143552 : ordinaryPi (FullData.A.row (143552 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 742711) := ⟨Elkies28.K28Z012.datum094.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143552 : Fin 149155) 742711
    Elkies28.K28Z012.datum094.translatedRoot Elkies28.K28Z012.datum095.translatedRoot Elkies28.K28Z012.datum096.translatedRoot
    Elkies28.K28Z012.datum094.exponent Elkies28.K28Z012.datum095.exponent Elkies28.K28Z012.datum096.exponent
    Elkies28.K28Z012.datum094.root Elkies28.K28Z012.datum095.root Elkies28.K28Z012.datum096.root
    59511 59512 59513
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum094 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum094 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum094 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59511, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum095 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum095 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum095 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59512, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum096 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum096 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum096 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59513, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143552) =
      [(59511, 2), (59512, 2), (59513, 2)])

/-- Fully split scalar CSR row 143553, above 742783. -/
theorem row_143553 : ordinaryPi (FullData.A.row (143553 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 742783) := ⟨Elkies28.K28Z012.datum097.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143553 : Fin 149155) 742783
    Elkies28.K28Z012.datum097.translatedRoot Elkies28.K28Z012.datum098.translatedRoot Elkies28.K28Z012.datum099.translatedRoot
    Elkies28.K28Z012.datum097.exponent Elkies28.K28Z012.datum098.exponent Elkies28.K28Z012.datum099.exponent
    Elkies28.K28Z012.datum097.root Elkies28.K28Z012.datum098.root Elkies28.K28Z012.datum099.root
    59514 59515 59516
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum097 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum097 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum097 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59514, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum098 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum098 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum098 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59515, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum099 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum099 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum099 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59516, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143553) =
      [(59514, 2), (59515, 2), (59516, 2)])

/-- Fully split scalar CSR row 143554, above 742909. -/
theorem row_143554 : ordinaryPi (FullData.A.row (143554 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 742909) := ⟨Elkies28.K28Z012.datum104.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143554 : Fin 149155) 742909
    Elkies28.K28Z012.datum104.translatedRoot Elkies28.K28Z012.datum105.translatedRoot Elkies28.K28Z012.datum106.translatedRoot
    Elkies28.K28Z012.datum104.exponent Elkies28.K28Z012.datum105.exponent Elkies28.K28Z012.datum106.exponent
    Elkies28.K28Z012.datum104.root Elkies28.K28Z012.datum105.root Elkies28.K28Z012.datum106.root
    59521 59522 59523
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum104 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum104 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum104 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59521, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum105 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum105 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum105 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59522, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum106 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum106 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum106 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59523, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143554) =
      [(59521, 2), (59522, 2), (59523, 2)])

/-- Fully split scalar CSR row 143555, above 742913. -/
theorem row_143555 : ordinaryPi (FullData.A.row (143555 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 742913) := ⟨Elkies28.K28Z012.datum107.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143555 : Fin 149155) 742913
    Elkies28.K28Z012.datum107.translatedRoot Elkies28.K28Z012.datum108.translatedRoot Elkies28.K28Z012.datum109.translatedRoot
    Elkies28.K28Z012.datum107.exponent Elkies28.K28Z012.datum108.exponent Elkies28.K28Z012.datum109.exponent
    Elkies28.K28Z012.datum107.root Elkies28.K28Z012.datum108.root Elkies28.K28Z012.datum109.root
    59524 59525 59526
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum107 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum107 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum107 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59524, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum108 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum108 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum108 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59525, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum109 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum109 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum109 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59526, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143555) =
      [(59524, 2), (59525, 2), (59526, 2)])

/-- Fully split scalar CSR row 143556, above 742943. -/
theorem row_143556 : ordinaryPi (FullData.A.row (143556 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 742943) := ⟨Elkies28.K28Z012.datum110.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143556 : Fin 149155) 742943
    Elkies28.K28Z012.datum110.translatedRoot Elkies28.K28Z012.datum111.translatedRoot Elkies28.K28Z012.datum112.translatedRoot
    Elkies28.K28Z012.datum110.exponent Elkies28.K28Z012.datum111.exponent Elkies28.K28Z012.datum112.exponent
    Elkies28.K28Z012.datum110.root Elkies28.K28Z012.datum111.root Elkies28.K28Z012.datum112.root
    59527 59528 59529
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum110 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum110 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum110 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59527, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum111 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum111 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum111 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59528, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum112 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum112 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum112 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59529, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143556) =
      [(59527, 2), (59528, 2), (59529, 2)])

/-- Fully split scalar CSR row 143557, above 742991. -/
theorem row_143557 : ordinaryPi (FullData.A.row (143557 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 742991) := ⟨Elkies28.K28Z012.datum115.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143557 : Fin 149155) 742991
    Elkies28.K28Z012.datum115.translatedRoot Elkies28.K28Z012.datum116.translatedRoot Elkies28.K28Z012.datum117.translatedRoot
    Elkies28.K28Z012.datum115.exponent Elkies28.K28Z012.datum116.exponent Elkies28.K28Z012.datum117.exponent
    Elkies28.K28Z012.datum115.root Elkies28.K28Z012.datum116.root Elkies28.K28Z012.datum117.root
    59532 59533 59534
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum115 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum115 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum115 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59532, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum116 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum116 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum116 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59533, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum117 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum117 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum117 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59534, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143557) =
      [(59532, 2), (59533, 2), (59534, 2)])

/-- Fully split scalar CSR row 143558, above 743047. -/
theorem row_143558 : ordinaryPi (FullData.A.row (143558 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 743047) := ⟨Elkies28.K28Z012.datum119.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143558 : Fin 149155) 743047
    Elkies28.K28Z012.datum119.translatedRoot Elkies28.K28Z012.datum120.translatedRoot Elkies28.K28Z012.datum121.translatedRoot
    Elkies28.K28Z012.datum119.exponent Elkies28.K28Z012.datum120.exponent Elkies28.K28Z012.datum121.exponent
    Elkies28.K28Z012.datum119.root Elkies28.K28Z012.datum120.root Elkies28.K28Z012.datum121.root
    59536 59537 59538
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum119 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum119 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum119 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59536, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum120 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum120 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum120 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59537, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum121 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum121 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum121 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59538, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143558) =
      [(59536, 2), (59537, 2), (59538, 2)])

/-- Fully split scalar CSR row 143559, above 743069. -/
theorem row_143559 : ordinaryPi (FullData.A.row (143559 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 743069) := ⟨Elkies28.K28Z012.datum123.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143559 : Fin 149155) 743069
    Elkies28.K28Z012.datum123.translatedRoot Elkies28.K28Z012.datum124.translatedRoot Elkies28.K28Z012.datum125.translatedRoot
    Elkies28.K28Z012.datum123.exponent Elkies28.K28Z012.datum124.exponent Elkies28.K28Z012.datum125.exponent
    Elkies28.K28Z012.datum123.root Elkies28.K28Z012.datum124.root Elkies28.K28Z012.datum125.root
    59540 59541 59542
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum123 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum123 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum123 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59540, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum124 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum124 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum124 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59541, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum125 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum125 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum125 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59542, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143559) =
      [(59540, 2), (59541, 2), (59542, 2)])

/-- Fully split scalar CSR row 143560, above 743129. -/
theorem row_143560 : ordinaryPi (FullData.A.row (143560 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 743129) := ⟨Elkies28.K28Z012.datum127.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143560 : Fin 149155) 743129
    Elkies28.K28Z012.datum127.translatedRoot Elkies28.K28Z012.datum128.translatedRoot Elkies28.K28Z012.datum129.translatedRoot
    Elkies28.K28Z012.datum127.exponent Elkies28.K28Z012.datum128.exponent Elkies28.K28Z012.datum129.exponent
    Elkies28.K28Z012.datum127.root Elkies28.K28Z012.datum128.root Elkies28.K28Z012.datum129.root
    59544 59545 59546
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum127 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum127 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum127 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59544, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum128 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum128 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum128 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59545, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum129 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum129 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum129 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59546, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143560) =
      [(59544, 2), (59545, 2), (59546, 2)])

/-- Fully split scalar CSR row 143561, above 743131. -/
theorem row_143561 : ordinaryPi (FullData.A.row (143561 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 743131) := ⟨Elkies28.K28Z012.datum130.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143561 : Fin 149155) 743131
    Elkies28.K28Z012.datum130.translatedRoot Elkies28.K28Z012.datum131.translatedRoot Elkies28.K28Z012.datum132.translatedRoot
    Elkies28.K28Z012.datum130.exponent Elkies28.K28Z012.datum131.exponent Elkies28.K28Z012.datum132.exponent
    Elkies28.K28Z012.datum130.root Elkies28.K28Z012.datum131.root Elkies28.K28Z012.datum132.root
    59547 59548 59549
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum130 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum130 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum130 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59547, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum131 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum131 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum131 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59548, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum132 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum132 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum132 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59549, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143561) =
      [(59547, 2), (59548, 2), (59549, 2)])

/-- Fully split scalar CSR row 143562, above 743137. -/
theorem row_143562 : ordinaryPi (FullData.A.row (143562 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 743137) := ⟨Elkies28.K28Z012.datum133.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143562 : Fin 149155) 743137
    Elkies28.K28Z012.datum133.translatedRoot Elkies28.K28Z012.datum134.translatedRoot Elkies28.K28Z012.datum135.translatedRoot
    Elkies28.K28Z012.datum133.exponent Elkies28.K28Z012.datum134.exponent Elkies28.K28Z012.datum135.exponent
    Elkies28.K28Z012.datum133.root Elkies28.K28Z012.datum134.root Elkies28.K28Z012.datum135.root
    59550 59551 59552
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum133 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum133 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum133 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59550, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum134 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum134 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum134 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59551, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum135 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum135 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum135 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59552, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143562) =
      [(59550, 2), (59551, 2), (59552, 2)])

/-- Fully split scalar CSR row 143563, above 743177. -/
theorem row_143563 : ordinaryPi (FullData.A.row (143563 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 743177) := ⟨Elkies28.K28Z012.datum139.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143563 : Fin 149155) 743177
    Elkies28.K28Z012.datum139.translatedRoot Elkies28.K28Z012.datum140.translatedRoot Elkies28.K28Z012.datum141.translatedRoot
    Elkies28.K28Z012.datum139.exponent Elkies28.K28Z012.datum140.exponent Elkies28.K28Z012.datum141.exponent
    Elkies28.K28Z012.datum139.root Elkies28.K28Z012.datum140.root Elkies28.K28Z012.datum141.root
    59556 59557 59558
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum139 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum139 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum139 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59556, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum140 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum140 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum140 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59557, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum141 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum141 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum141 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59558, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143563) =
      [(59556, 2), (59557, 2), (59558, 2)])

/-- Fully split scalar CSR row 143564, above 743251. -/
theorem row_143564 : ordinaryPi (FullData.A.row (143564 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 743251) := ⟨Elkies28.K28Z012.datum143.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143564 : Fin 149155) 743251
    Elkies28.K28Z012.datum143.translatedRoot Elkies28.K28Z012.datum144.translatedRoot Elkies28.K28Z012.datum145.translatedRoot
    Elkies28.K28Z012.datum143.exponent Elkies28.K28Z012.datum144.exponent Elkies28.K28Z012.datum145.exponent
    Elkies28.K28Z012.datum143.root Elkies28.K28Z012.datum144.root Elkies28.K28Z012.datum145.root
    59560 59561 59562
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum143 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum143 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum143 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59560, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum144 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum144 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum144 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59561, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum145 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum145 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum145 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59562, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143564) =
      [(59560, 2), (59561, 2), (59562, 2)])

/-- Fully split scalar CSR row 143565, above 743333. -/
theorem row_143565 : ordinaryPi (FullData.A.row (143565 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 743333) := ⟨Elkies28.K28Z012.datum148.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143565 : Fin 149155) 743333
    Elkies28.K28Z012.datum148.translatedRoot Elkies28.K28Z012.datum149.translatedRoot Elkies28.K28Z012.datum150.translatedRoot
    Elkies28.K28Z012.datum148.exponent Elkies28.K28Z012.datum149.exponent Elkies28.K28Z012.datum150.exponent
    Elkies28.K28Z012.datum148.root Elkies28.K28Z012.datum149.root Elkies28.K28Z012.datum150.root
    59565 59566 59567
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum148 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum148 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum148 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59565, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum149 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum149 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum149 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59566, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum150 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum150 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum150 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59567, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143565) =
      [(59565, 2), (59566, 2), (59567, 2)])

/-- Fully split scalar CSR row 143566, above 743447. -/
theorem row_143566 : ordinaryPi (FullData.A.row (143566 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 743447) := ⟨Elkies28.K28Z012.datum154.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143566 : Fin 149155) 743447
    Elkies28.K28Z012.datum154.translatedRoot Elkies28.K28Z012.datum155.translatedRoot Elkies28.K28Z012.datum156.translatedRoot
    Elkies28.K28Z012.datum154.exponent Elkies28.K28Z012.datum155.exponent Elkies28.K28Z012.datum156.exponent
    Elkies28.K28Z012.datum154.root Elkies28.K28Z012.datum155.root Elkies28.K28Z012.datum156.root
    59571 59572 59573
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum154 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum154 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum154 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59571, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum155 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum155 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum155 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59572, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum156 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum156 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum156 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59573, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143566) =
      [(59571, 2), (59572, 2), (59573, 2)])

/-- Fully split scalar CSR row 143567, above 743507. -/
theorem row_143567 : ordinaryPi (FullData.A.row (143567 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 743507) := ⟨Elkies28.K28Z012.datum157.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143567 : Fin 149155) 743507
    Elkies28.K28Z012.datum157.translatedRoot Elkies28.K28Z012.datum158.translatedRoot Elkies28.K28Z012.datum159.translatedRoot
    Elkies28.K28Z012.datum157.exponent Elkies28.K28Z012.datum158.exponent Elkies28.K28Z012.datum159.exponent
    Elkies28.K28Z012.datum157.root Elkies28.K28Z012.datum158.root Elkies28.K28Z012.datum159.root
    59574 59575 59576
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum157 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum157 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum157 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59574, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum158 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum158 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum158 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59575, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum159 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum159 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum159 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59576, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143567) =
      [(59574, 2), (59575, 2), (59576, 2)])

/-- Fully split scalar CSR row 143568, above 743669. -/
theorem row_143568 : ordinaryPi (FullData.A.row (143568 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 743669) := ⟨Elkies28.K28Z012.datum165.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143568 : Fin 149155) 743669
    Elkies28.K28Z012.datum165.translatedRoot Elkies28.K28Z012.datum166.translatedRoot Elkies28.K28Z012.datum167.translatedRoot
    Elkies28.K28Z012.datum165.exponent Elkies28.K28Z012.datum166.exponent Elkies28.K28Z012.datum167.exponent
    Elkies28.K28Z012.datum165.root Elkies28.K28Z012.datum166.root Elkies28.K28Z012.datum167.root
    59582 59583 59584
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum165 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum165 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum165 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59582, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum166 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum166 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum166 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59583, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum167 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum167 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum167 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59584, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143568) =
      [(59582, 2), (59583, 2), (59584, 2)])

/-- Fully split scalar CSR row 143569, above 743791. -/
theorem row_143569 : ordinaryPi (FullData.A.row (143569 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 743791) := ⟨Elkies28.K28Z012.datum170.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143569 : Fin 149155) 743791
    Elkies28.K28Z012.datum170.translatedRoot Elkies28.K28Z012.datum171.translatedRoot Elkies28.K28Z012.datum172.translatedRoot
    Elkies28.K28Z012.datum170.exponent Elkies28.K28Z012.datum171.exponent Elkies28.K28Z012.datum172.exponent
    Elkies28.K28Z012.datum170.root Elkies28.K28Z012.datum171.root Elkies28.K28Z012.datum172.root
    59587 59588 59589
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum170 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum170 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum170 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59587, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum171 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum171 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum171 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59588, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum172 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum172 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum172 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59589, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143569) =
      [(59587, 2), (59588, 2), (59589, 2)])

/-- Fully split scalar CSR row 143570, above 743881. -/
theorem row_143570 : ordinaryPi (FullData.A.row (143570 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 743881) := ⟨Elkies28.K28Z012.datum176.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143570 : Fin 149155) 743881
    Elkies28.K28Z012.datum176.translatedRoot Elkies28.K28Z012.datum177.translatedRoot Elkies28.K28Z012.datum178.translatedRoot
    Elkies28.K28Z012.datum176.exponent Elkies28.K28Z012.datum177.exponent Elkies28.K28Z012.datum178.exponent
    Elkies28.K28Z012.datum176.root Elkies28.K28Z012.datum177.root Elkies28.K28Z012.datum178.root
    59593 59594 59595
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum176 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum176 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum176 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59593, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum177 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum177 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum177 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59594, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum178 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum178 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum178 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59595, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143570) =
      [(59593, 2), (59594, 2), (59595, 2)])

/-- Fully split scalar CSR row 143571, above 743921. -/
theorem row_143571 : ordinaryPi (FullData.A.row (143571 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 743921) := ⟨Elkies28.K28Z012.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143571 : Fin 149155) 743921
    Elkies28.K28Z012.datum181.translatedRoot Elkies28.K28Z012.datum182.translatedRoot Elkies28.K28Z012.datum183.translatedRoot
    Elkies28.K28Z012.datum181.exponent Elkies28.K28Z012.datum182.exponent Elkies28.K28Z012.datum183.exponent
    Elkies28.K28Z012.datum181.root Elkies28.K28Z012.datum182.root Elkies28.K28Z012.datum183.root
    59598 59599 59600
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum181 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum181 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum181 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59598, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum182 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum182 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum182 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59599, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum183 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum183 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum183 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59600, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143571) =
      [(59598, 2), (59599, 2), (59600, 2)])

/-- Fully split scalar CSR row 143572, above 744083. -/
theorem row_143572 : ordinaryPi (FullData.A.row (143572 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 744083) := ⟨Elkies28.K28Z012.datum189.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143572 : Fin 149155) 744083
    Elkies28.K28Z012.datum189.translatedRoot Elkies28.K28Z012.datum190.translatedRoot Elkies28.K28Z012.datum191.translatedRoot
    Elkies28.K28Z012.datum189.exponent Elkies28.K28Z012.datum190.exponent Elkies28.K28Z012.datum191.exponent
    Elkies28.K28Z012.datum189.root Elkies28.K28Z012.datum190.root Elkies28.K28Z012.datum191.root
    59606 59607 59608
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum189 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum189 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum189 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59606, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum190 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum190 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum190 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59607, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum191 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum191 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum191 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59608, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143572) =
      [(59606, 2), (59607, 2), (59608, 2)])

/-- Fully split scalar CSR row 143573, above 744137. -/
theorem row_143573 : ordinaryPi (FullData.A.row (143573 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 744137) := ⟨Elkies28.K28Z012.datum194.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143573 : Fin 149155) 744137
    Elkies28.K28Z012.datum194.translatedRoot Elkies28.K28Z012.datum195.translatedRoot Elkies28.K28Z012.datum196.translatedRoot
    Elkies28.K28Z012.datum194.exponent Elkies28.K28Z012.datum195.exponent Elkies28.K28Z012.datum196.exponent
    Elkies28.K28Z012.datum194.root Elkies28.K28Z012.datum195.root Elkies28.K28Z012.datum196.root
    59611 59612 59613
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum194 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum194 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum194 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59611, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum195 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum195 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum195 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59612, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum196 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum196 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum196 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59613, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143573) =
      [(59611, 2), (59612, 2), (59613, 2)])

/-- Fully split scalar CSR row 143574, above 744199. -/
theorem row_143574 : ordinaryPi (FullData.A.row (143574 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 744199) := ⟨Elkies28.K28Z012.datum197.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143574 : Fin 149155) 744199
    Elkies28.K28Z012.datum197.translatedRoot Elkies28.K28Z012.datum198.translatedRoot Elkies28.K28Z012.datum199.translatedRoot
    Elkies28.K28Z012.datum197.exponent Elkies28.K28Z012.datum198.exponent Elkies28.K28Z012.datum199.exponent
    Elkies28.K28Z012.datum197.root Elkies28.K28Z012.datum198.root Elkies28.K28Z012.datum199.root
    59614 59615 59616
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum197 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum197 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum197 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59614, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum198 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum198 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum198 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59615, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum199 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum199 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum199 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59616, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143574) =
      [(59614, 2), (59615, 2), (59616, 2)])

/-- Fully split scalar CSR row 143575, above 744221. -/
theorem row_143575 : ordinaryPi (FullData.A.row (143575 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 744221) := ⟨Elkies28.K28Z012.datum200.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143575 : Fin 149155) 744221
    Elkies28.K28Z012.datum200.translatedRoot Elkies28.K28Z012.datum201.translatedRoot Elkies28.K28Z012.datum202.translatedRoot
    Elkies28.K28Z012.datum200.exponent Elkies28.K28Z012.datum201.exponent Elkies28.K28Z012.datum202.exponent
    Elkies28.K28Z012.datum200.root Elkies28.K28Z012.datum201.root Elkies28.K28Z012.datum202.root
    59617 59618 59619
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum200 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum200 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum200 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59617, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum201 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum201 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum201 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59618, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum202 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum202 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum202 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59619, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143575) =
      [(59617, 2), (59618, 2), (59619, 2)])

/-- Fully split scalar CSR row 143576, above 744253. -/
theorem row_143576 : ordinaryPi (FullData.A.row (143576 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 744253) := ⟨Elkies28.K28Z012.datum205.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143576 : Fin 149155) 744253
    Elkies28.K28Z012.datum205.translatedRoot Elkies28.K28Z012.datum206.translatedRoot Elkies28.K28Z012.datum207.translatedRoot
    Elkies28.K28Z012.datum205.exponent Elkies28.K28Z012.datum206.exponent Elkies28.K28Z012.datum207.exponent
    Elkies28.K28Z012.datum205.root Elkies28.K28Z012.datum206.root Elkies28.K28Z012.datum207.root
    59622 59623 59624
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum205 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum205 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum205 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59622, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum206 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum206 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum206 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59623, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum207 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum207 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum207 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59624, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143576) =
      [(59622, 2), (59623, 2), (59624, 2)])

/-- Fully split scalar CSR row 143577, above 744503. -/
theorem row_143577 : ordinaryPi (FullData.A.row (143577 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 744503) := ⟨Elkies28.K28Z012.datum213.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143577 : Fin 149155) 744503
    Elkies28.K28Z012.datum213.translatedRoot Elkies28.K28Z012.datum214.translatedRoot Elkies28.K28Z012.datum215.translatedRoot
    Elkies28.K28Z012.datum213.exponent Elkies28.K28Z012.datum214.exponent Elkies28.K28Z012.datum215.exponent
    Elkies28.K28Z012.datum213.root Elkies28.K28Z012.datum214.root Elkies28.K28Z012.datum215.root
    59630 59631 59632
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum213 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum213 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum213 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59630, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum214 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum214 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum214 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59631, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum215 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum215 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum215 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59632, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143577) =
      [(59630, 2), (59631, 2), (59632, 2)])

/-- Fully split scalar CSR row 143578, above 744547. -/
theorem row_143578 : ordinaryPi (FullData.A.row (143578 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 744547) := ⟨Elkies28.K28Z012.datum217.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143578 : Fin 149155) 744547
    Elkies28.K28Z012.datum217.translatedRoot Elkies28.K28Z012.datum218.translatedRoot Elkies28.K28Z012.datum219.translatedRoot
    Elkies28.K28Z012.datum217.exponent Elkies28.K28Z012.datum218.exponent Elkies28.K28Z012.datum219.exponent
    Elkies28.K28Z012.datum217.root Elkies28.K28Z012.datum218.root Elkies28.K28Z012.datum219.root
    59634 59635 59636
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum217 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum217 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum217 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59634, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum218 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum218 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum218 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59635, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum219 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum219 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum219 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59636, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143578) =
      [(59634, 2), (59635, 2), (59636, 2)])

/-- Fully split scalar CSR row 143579, above 744661. -/
theorem row_143579 : ordinaryPi (FullData.A.row (143579 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 744661) := ⟨Elkies28.K28Z012.datum224.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143579 : Fin 149155) 744661
    Elkies28.K28Z012.datum224.translatedRoot Elkies28.K28Z012.datum225.translatedRoot Elkies28.K28Z012.datum226.translatedRoot
    Elkies28.K28Z012.datum224.exponent Elkies28.K28Z012.datum225.exponent Elkies28.K28Z012.datum226.exponent
    Elkies28.K28Z012.datum224.root Elkies28.K28Z012.datum225.root Elkies28.K28Z012.datum226.root
    59641 59642 59643
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum224 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum224 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum224 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59641, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum225 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum225 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum225 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59642, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum226 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum226 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum226 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59643, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143579) =
      [(59641, 2), (59642, 2), (59643, 2)])

/-- Fully split scalar CSR row 143580, above 744767. -/
theorem row_143580 : ordinaryPi (FullData.A.row (143580 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 744767) := ⟨Elkies28.K28Z012.datum230.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143580 : Fin 149155) 744767
    Elkies28.K28Z012.datum230.translatedRoot Elkies28.K28Z012.datum231.translatedRoot Elkies28.K28Z012.datum232.translatedRoot
    Elkies28.K28Z012.datum230.exponent Elkies28.K28Z012.datum231.exponent Elkies28.K28Z012.datum232.exponent
    Elkies28.K28Z012.datum230.root Elkies28.K28Z012.datum231.root Elkies28.K28Z012.datum232.root
    59647 59648 59649
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum230 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum230 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum230 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59647, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum231 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum231 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum231 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59648, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum232 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum232 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum232 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59649, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143580) =
      [(59647, 2), (59648, 2), (59649, 2)])

/-- Fully split scalar CSR row 143581, above 744941. -/
theorem row_143581 : ordinaryPi (FullData.A.row (143581 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 744941) := ⟨Elkies28.K28Z012.datum241.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143581 : Fin 149155) 744941
    Elkies28.K28Z012.datum241.translatedRoot Elkies28.K28Z012.datum242.translatedRoot Elkies28.K28Z012.datum243.translatedRoot
    Elkies28.K28Z012.datum241.exponent Elkies28.K28Z012.datum242.exponent Elkies28.K28Z012.datum243.exponent
    Elkies28.K28Z012.datum241.root Elkies28.K28Z012.datum242.root Elkies28.K28Z012.datum243.root
    59658 59659 59660
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum241 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum241 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum241 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59658, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum242 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum242 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum242 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59659, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum243 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum243 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum243 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59660, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143581) =
      [(59658, 2), (59659, 2), (59660, 2)])

/-- Fully split scalar CSR row 143582, above 744959. -/
theorem row_143582 : ordinaryPi (FullData.A.row (143582 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 744959) := ⟨Elkies28.K28Z012.datum244.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143582 : Fin 149155) 744959
    Elkies28.K28Z012.datum244.translatedRoot Elkies28.K28Z012.datum245.translatedRoot Elkies28.K28Z012.datum246.translatedRoot
    Elkies28.K28Z012.datum244.exponent Elkies28.K28Z012.datum245.exponent Elkies28.K28Z012.datum246.exponent
    Elkies28.K28Z012.datum244.root Elkies28.K28Z012.datum245.root Elkies28.K28Z012.datum246.root
    59661 59662 59663
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum244 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum244 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum244 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59661, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum245 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum245 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum245 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59662, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum246 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum246 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum246 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59663, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143582) =
      [(59661, 2), (59662, 2), (59663, 2)])

/-- Fully split scalar CSR row 143583, above 745001. -/
theorem row_143583 : ordinaryPi (FullData.A.row (143583 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 745001) := ⟨Elkies28.K28Z012.datum247.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143583 : Fin 149155) 745001
    Elkies28.K28Z012.datum247.translatedRoot Elkies28.K28Z012.datum248.translatedRoot Elkies28.K28Z012.datum249.translatedRoot
    Elkies28.K28Z012.datum247.exponent Elkies28.K28Z012.datum248.exponent Elkies28.K28Z012.datum249.exponent
    Elkies28.K28Z012.datum247.root Elkies28.K28Z012.datum248.root Elkies28.K28Z012.datum249.root
    59664 59665 59666
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum247 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum247 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum247 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59664, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum248 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum248 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum248 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59665, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum249 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum249 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum249 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59666, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143583) =
      [(59664, 2), (59665, 2), (59666, 2)])

/-- Fully split scalar CSR row 143584, above 745033. -/
theorem row_143584 : ordinaryPi (FullData.A.row (143584 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 745033) := ⟨Elkies28.K28Z012.datum252.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143584 : Fin 149155) 745033
    Elkies28.K28Z012.datum252.translatedRoot Elkies28.K28Z012.datum253.translatedRoot Elkies28.K28Z012.datum254.translatedRoot
    Elkies28.K28Z012.datum252.exponent Elkies28.K28Z012.datum253.exponent Elkies28.K28Z012.datum254.exponent
    Elkies28.K28Z012.datum252.root Elkies28.K28Z012.datum253.root Elkies28.K28Z012.datum254.root
    59669 59670 59671
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum252 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum252 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum252 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59669, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum253 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum253 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum253 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59670, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum254 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum254 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum254 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59671, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143584) =
      [(59669, 2), (59670, 2), (59671, 2)])

/-- Fully split scalar CSR row 143585, above 745201. -/
theorem row_143585 : ordinaryPi (FullData.A.row (143585 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 745201) := ⟨Elkies28.K28Z012.datum262.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143585 : Fin 149155) 745201
    Elkies28.K28Z012.datum262.translatedRoot Elkies28.K28Z012.datum263.translatedRoot Elkies28.K28Z012.datum264.translatedRoot
    Elkies28.K28Z012.datum262.exponent Elkies28.K28Z012.datum263.exponent Elkies28.K28Z012.datum264.exponent
    Elkies28.K28Z012.datum262.root Elkies28.K28Z012.datum263.root Elkies28.K28Z012.datum264.root
    59679 59680 59681
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum262 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum262 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum262 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59679, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum263 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum263 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum263 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59680, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum264 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum264 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum264 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59681, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143585) =
      [(59679, 2), (59680, 2), (59681, 2)])

/-- Fully split scalar CSR row 143586, above 745357. -/
theorem row_143586 : ordinaryPi (FullData.A.row (143586 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 745357) := ⟨Elkies28.K28Z012.datum271.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143586 : Fin 149155) 745357
    Elkies28.K28Z012.datum271.translatedRoot Elkies28.K28Z012.datum272.translatedRoot Elkies28.K28Z012.datum273.translatedRoot
    Elkies28.K28Z012.datum271.exponent Elkies28.K28Z012.datum272.exponent Elkies28.K28Z012.datum273.exponent
    Elkies28.K28Z012.datum271.root Elkies28.K28Z012.datum272.root Elkies28.K28Z012.datum273.root
    59688 59689 59690
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum271 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum271 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum271 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59688, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum272 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum272 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum272 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59689, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum273 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum273 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum273 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59690, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143586) =
      [(59688, 2), (59689, 2), (59690, 2)])

/-- Fully split scalar CSR row 143587, above 745397. -/
theorem row_143587 : ordinaryPi (FullData.A.row (143587 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 745397) := ⟨Elkies28.K28Z012.datum276.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143587 : Fin 149155) 745397
    Elkies28.K28Z012.datum276.translatedRoot Elkies28.K28Z012.datum277.translatedRoot Elkies28.K28Z012.datum278.translatedRoot
    Elkies28.K28Z012.datum276.exponent Elkies28.K28Z012.datum277.exponent Elkies28.K28Z012.datum278.exponent
    Elkies28.K28Z012.datum276.root Elkies28.K28Z012.datum277.root Elkies28.K28Z012.datum278.root
    59693 59694 59695
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum276 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum276 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum276 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59693, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum277 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum277 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum277 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59694, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum278 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum278 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum278 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59695, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143587) =
      [(59693, 2), (59694, 2), (59695, 2)])

/-- Fully split scalar CSR row 143588, above 745517. -/
theorem row_143588 : ordinaryPi (FullData.A.row (143588 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 745517) := ⟨Elkies28.K28Z012.datum281.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143588 : Fin 149155) 745517
    Elkies28.K28Z012.datum281.translatedRoot Elkies28.K28Z012.datum282.translatedRoot Elkies28.K28Z012.datum283.translatedRoot
    Elkies28.K28Z012.datum281.exponent Elkies28.K28Z012.datum282.exponent Elkies28.K28Z012.datum283.exponent
    Elkies28.K28Z012.datum281.root Elkies28.K28Z012.datum282.root Elkies28.K28Z012.datum283.root
    59698 59699 59700
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum281 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum281 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum281 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59698, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum282 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum282 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum282 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59699, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum283 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum283 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum283 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59700, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143588) =
      [(59698, 2), (59699, 2), (59700, 2)])

/-- Fully split scalar CSR row 143589, above 745697. -/
theorem row_143589 : ordinaryPi (FullData.A.row (143589 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 745697) := ⟨Elkies28.K28Z012.datum288.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143589 : Fin 149155) 745697
    Elkies28.K28Z012.datum288.translatedRoot Elkies28.K28Z012.datum289.translatedRoot Elkies28.K28Z012.datum290.translatedRoot
    Elkies28.K28Z012.datum288.exponent Elkies28.K28Z012.datum289.exponent Elkies28.K28Z012.datum290.exponent
    Elkies28.K28Z012.datum288.root Elkies28.K28Z012.datum289.root Elkies28.K28Z012.datum290.root
    59705 59706 59707
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum288 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum288 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum288 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59705, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum289 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum289 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum289 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59706, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum290 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum290 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum290 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59707, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143589) =
      [(59705, 2), (59706, 2), (59707, 2)])

/-- Fully split scalar CSR row 143590, above 745733. -/
theorem row_143590 : ordinaryPi (FullData.A.row (143590 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 745733) := ⟨Elkies28.K28Z012.datum293.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143590 : Fin 149155) 745733
    Elkies28.K28Z012.datum293.translatedRoot Elkies28.K28Z012.datum294.translatedRoot Elkies28.K28Z012.datum295.translatedRoot
    Elkies28.K28Z012.datum293.exponent Elkies28.K28Z012.datum294.exponent Elkies28.K28Z012.datum295.exponent
    Elkies28.K28Z012.datum293.root Elkies28.K28Z012.datum294.root Elkies28.K28Z012.datum295.root
    59710 59711 59712
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum293 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum293 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum293 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59710, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum294 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum294 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum294 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59711, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum295 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum295 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum295 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59712, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143590) =
      [(59710, 2), (59711, 2), (59712, 2)])

/-- Fully split scalar CSR row 143591, above 745753. -/
theorem row_143591 : ordinaryPi (FullData.A.row (143591 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 745753) := ⟨Elkies28.K28Z012.datum298.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143591 : Fin 149155) 745753
    Elkies28.K28Z012.datum298.translatedRoot Elkies28.K28Z012.datum299.translatedRoot Elkies28.K28Z012.datum300.translatedRoot
    Elkies28.K28Z012.datum298.exponent Elkies28.K28Z012.datum299.exponent Elkies28.K28Z012.datum300.exponent
    Elkies28.K28Z012.datum298.root Elkies28.K28Z012.datum299.root Elkies28.K28Z012.datum300.root
    59715 59716 59717
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum298 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum298 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum298 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59715, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum299 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum299 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum299 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum300 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum300 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum300 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59717, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143591) =
      [(59715, 2), (59716, 2), (59717, 2)])

/-- Fully split scalar CSR row 143592, above 745859. -/
theorem row_143592 : ordinaryPi (FullData.A.row (143592 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 745859) := ⟨Elkies28.K28Z012.datum302.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143592 : Fin 149155) 745859
    Elkies28.K28Z012.datum302.translatedRoot Elkies28.K28Z012.datum303.translatedRoot Elkies28.K28Z012.datum304.translatedRoot
    Elkies28.K28Z012.datum302.exponent Elkies28.K28Z012.datum303.exponent Elkies28.K28Z012.datum304.exponent
    Elkies28.K28Z012.datum302.root Elkies28.K28Z012.datum303.root Elkies28.K28Z012.datum304.root
    59719 59720 59721
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum302 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum302 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum302 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59719, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum303 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum303 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum303 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59720, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum304 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum304 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum304 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59721, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143592) =
      [(59719, 2), (59720, 2), (59721, 2)])

/-- Fully split scalar CSR row 143593, above 745873. -/
theorem row_143593 : ordinaryPi (FullData.A.row (143593 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 745873) := ⟨Elkies28.K28Z012.datum305.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143593 : Fin 149155) 745873
    Elkies28.K28Z012.datum305.translatedRoot Elkies28.K28Z012.datum306.translatedRoot Elkies28.K28Z012.datum307.translatedRoot
    Elkies28.K28Z012.datum305.exponent Elkies28.K28Z012.datum306.exponent Elkies28.K28Z012.datum307.exponent
    Elkies28.K28Z012.datum305.root Elkies28.K28Z012.datum306.root Elkies28.K28Z012.datum307.root
    59722 59723 59724
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum305 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum305 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum305 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59722, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum306 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum306 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum306 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59723, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum307 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum307 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum307 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59724, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143593) =
      [(59722, 2), (59723, 2), (59724, 2)])

/-- Fully split scalar CSR row 143594, above 746167. -/
theorem row_143594 : ordinaryPi (FullData.A.row (143594 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 746167) := ⟨Elkies28.K28Z012.datum321.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143594 : Fin 149155) 746167
    Elkies28.K28Z012.datum321.translatedRoot Elkies28.K28Z012.datum322.translatedRoot Elkies28.K28Z012.datum323.translatedRoot
    Elkies28.K28Z012.datum321.exponent Elkies28.K28Z012.datum322.exponent Elkies28.K28Z012.datum323.exponent
    Elkies28.K28Z012.datum321.root Elkies28.K28Z012.datum322.root Elkies28.K28Z012.datum323.root
    59738 59739 59740
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum321 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum321 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum321 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59738, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum322 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum322 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum322 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59739, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum323 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum323 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum323 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59740, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143594) =
      [(59738, 2), (59739, 2), (59740, 2)])

/-- Fully split scalar CSR row 143595, above 746231. -/
theorem row_143595 : ordinaryPi (FullData.A.row (143595 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 746231) := ⟨Elkies28.K28Z012.datum330.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143595 : Fin 149155) 746231
    Elkies28.K28Z012.datum330.translatedRoot Elkies28.K28Z012.datum331.translatedRoot Elkies28.K28Z012.datum332.translatedRoot
    Elkies28.K28Z012.datum330.exponent Elkies28.K28Z012.datum331.exponent Elkies28.K28Z012.datum332.exponent
    Elkies28.K28Z012.datum330.root Elkies28.K28Z012.datum331.root Elkies28.K28Z012.datum332.root
    59747 59748 59749
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum330 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum330 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum330 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59747, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum331 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum331 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum331 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59748, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum332 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum332 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum332 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59749, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143595) =
      [(59747, 2), (59748, 2), (59749, 2)])

/-- Fully split scalar CSR row 143596, above 746329. -/
theorem row_143596 : ordinaryPi (FullData.A.row (143596 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 746329) := ⟨Elkies28.K28Z012.datum337.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143596 : Fin 149155) 746329
    Elkies28.K28Z012.datum337.translatedRoot Elkies28.K28Z012.datum338.translatedRoot Elkies28.K28Z012.datum339.translatedRoot
    Elkies28.K28Z012.datum337.exponent Elkies28.K28Z012.datum338.exponent Elkies28.K28Z012.datum339.exponent
    Elkies28.K28Z012.datum337.root Elkies28.K28Z012.datum338.root Elkies28.K28Z012.datum339.root
    59754 59755 59756
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum337 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum337 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum337 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59754, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum338 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum338 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum338 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59755, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum339 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum339 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum339 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59756, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143596) =
      [(59754, 2), (59755, 2), (59756, 2)])

/-- Fully split scalar CSR row 143597, above 746411. -/
theorem row_143597 : ordinaryPi (FullData.A.row (143597 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 746411) := ⟨Elkies28.K28Z012.datum342.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143597 : Fin 149155) 746411
    Elkies28.K28Z012.datum342.translatedRoot Elkies28.K28Z012.datum343.translatedRoot Elkies28.K28Z012.datum344.translatedRoot
    Elkies28.K28Z012.datum342.exponent Elkies28.K28Z012.datum343.exponent Elkies28.K28Z012.datum344.exponent
    Elkies28.K28Z012.datum342.root Elkies28.K28Z012.datum343.root Elkies28.K28Z012.datum344.root
    59759 59760 59761
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum342 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum342 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum342 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59759, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum343 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum343 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum343 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59760, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum344 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum344 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum344 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59761, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143597) =
      [(59759, 2), (59760, 2), (59761, 2)])

/-- Fully split scalar CSR row 143598, above 746429. -/
theorem row_143598 : ordinaryPi (FullData.A.row (143598 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 746429) := ⟨Elkies28.K28Z012.datum346.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143598 : Fin 149155) 746429
    Elkies28.K28Z012.datum346.translatedRoot Elkies28.K28Z012.datum347.translatedRoot Elkies28.K28Z012.datum348.translatedRoot
    Elkies28.K28Z012.datum346.exponent Elkies28.K28Z012.datum347.exponent Elkies28.K28Z012.datum348.exponent
    Elkies28.K28Z012.datum346.root Elkies28.K28Z012.datum347.root Elkies28.K28Z012.datum348.root
    59763 59764 59765
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum346 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum346 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum346 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59763, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum347 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum347 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum347 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59764, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum348 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum348 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum348 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59765, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143598) =
      [(59763, 2), (59764, 2), (59765, 2)])

/-- Fully split scalar CSR row 143599, above 746483. -/
theorem row_143599 : ordinaryPi (FullData.A.row (143599 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 746483) := ⟨Elkies28.K28Z012.datum351.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143599 : Fin 149155) 746483
    Elkies28.K28Z012.datum351.translatedRoot Elkies28.K28Z012.datum352.translatedRoot Elkies28.K28Z012.datum353.translatedRoot
    Elkies28.K28Z012.datum351.exponent Elkies28.K28Z012.datum352.exponent Elkies28.K28Z012.datum353.exponent
    Elkies28.K28Z012.datum351.root Elkies28.K28Z012.datum352.root Elkies28.K28Z012.datum353.root
    59768 59769 59770
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum351 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum351 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum351 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59768, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum352 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum352 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum352 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59769, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum353 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum353 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum353 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59770, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143599) =
      [(59768, 2), (59769, 2), (59770, 2)])

/-- Fully split scalar CSR row 143600, above 746507. -/
theorem row_143600 : ordinaryPi (FullData.A.row (143600 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 746507) := ⟨Elkies28.K28Z012.datum355.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143600 : Fin 149155) 746507
    Elkies28.K28Z012.datum355.translatedRoot Elkies28.K28Z012.datum356.translatedRoot Elkies28.K28Z012.datum357.translatedRoot
    Elkies28.K28Z012.datum355.exponent Elkies28.K28Z012.datum356.exponent Elkies28.K28Z012.datum357.exponent
    Elkies28.K28Z012.datum355.root Elkies28.K28Z012.datum356.root Elkies28.K28Z012.datum357.root
    59772 59773 59774
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum355 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum355 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum355 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59772, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum356 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum356 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum356 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59773, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum357 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum357 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum357 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59774, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143600) =
      [(59772, 2), (59773, 2), (59774, 2)])

/-- Fully split scalar CSR row 143601, above 746563. -/
theorem row_143601 : ordinaryPi (FullData.A.row (143601 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 746563) := ⟨Elkies28.K28Z012.datum362.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143601 : Fin 149155) 746563
    Elkies28.K28Z012.datum362.translatedRoot Elkies28.K28Z012.datum363.translatedRoot Elkies28.K28Z012.datum364.translatedRoot
    Elkies28.K28Z012.datum362.exponent Elkies28.K28Z012.datum363.exponent Elkies28.K28Z012.datum364.exponent
    Elkies28.K28Z012.datum362.root Elkies28.K28Z012.datum363.root Elkies28.K28Z012.datum364.root
    59779 59780 59781
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum362 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum362 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum362 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59779, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum363 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum363 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum363 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum364 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum364 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum364 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59781, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143601) =
      [(59779, 2), (59780, 2), (59781, 2)])

/-- Fully split scalar CSR row 143602, above 746747. -/
theorem row_143602 : ordinaryPi (FullData.A.row (143602 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 746747) := ⟨Elkies28.K28Z012.datum371.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143602 : Fin 149155) 746747
    Elkies28.K28Z012.datum371.translatedRoot Elkies28.K28Z012.datum372.translatedRoot Elkies28.K28Z012.datum373.translatedRoot
    Elkies28.K28Z012.datum371.exponent Elkies28.K28Z012.datum372.exponent Elkies28.K28Z012.datum373.exponent
    Elkies28.K28Z012.datum371.root Elkies28.K28Z012.datum372.root Elkies28.K28Z012.datum373.root
    59788 59789 59790
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum371 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum371 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum371 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59788, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum372 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum372 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum372 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59789, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum373 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum373 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum373 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59790, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143602) =
      [(59788, 2), (59789, 2), (59790, 2)])

/-- Fully split scalar CSR row 143603, above 746749. -/
theorem row_143603 : ordinaryPi (FullData.A.row (143603 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 746749) := ⟨Elkies28.K28Z012.datum374.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143603 : Fin 149155) 746749
    Elkies28.K28Z012.datum374.translatedRoot Elkies28.K28Z012.datum375.translatedRoot Elkies28.K28Z012.datum376.translatedRoot
    Elkies28.K28Z012.datum374.exponent Elkies28.K28Z012.datum375.exponent Elkies28.K28Z012.datum376.exponent
    Elkies28.K28Z012.datum374.root Elkies28.K28Z012.datum375.root Elkies28.K28Z012.datum376.root
    59791 59792 59793
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum374 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum374 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum374 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59791, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum375 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum375 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum375 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59792, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum376 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum376 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum376 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59793, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143603) =
      [(59791, 2), (59792, 2), (59793, 2)])

/-- Fully split scalar CSR row 143604, above 746797. -/
theorem row_143604 : ordinaryPi (FullData.A.row (143604 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 746797) := ⟨Elkies28.K28Z012.datum378.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143604 : Fin 149155) 746797
    Elkies28.K28Z012.datum378.translatedRoot Elkies28.K28Z012.datum379.translatedRoot Elkies28.K28Z012.datum380.translatedRoot
    Elkies28.K28Z012.datum378.exponent Elkies28.K28Z012.datum379.exponent Elkies28.K28Z012.datum380.exponent
    Elkies28.K28Z012.datum378.root Elkies28.K28Z012.datum379.root Elkies28.K28Z012.datum380.root
    59795 59796 59797
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum378 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum378 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum378 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59795, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum379 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum379 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum379 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59796, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum380 ∈ Elkies28.K28C298.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum380 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum380 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59797, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143604) =
      [(59795, 2), (59796, 2), (59797, 2)])

/-- Fully split scalar CSR row 143605, above 746869. -/
theorem row_143605 : ordinaryPi (FullData.A.row (143605 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 746869) := ⟨Elkies28.K28Z012.datum384.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143605 : Fin 149155) 746869
    Elkies28.K28Z012.datum384.translatedRoot Elkies28.K28Z012.datum385.translatedRoot Elkies28.K28Z012.datum386.translatedRoot
    Elkies28.K28Z012.datum384.exponent Elkies28.K28Z012.datum385.exponent Elkies28.K28Z012.datum386.exponent
    Elkies28.K28Z012.datum384.root Elkies28.K28Z012.datum385.root Elkies28.K28Z012.datum386.root
    59801 59802 59803
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum384 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum384 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum384 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59801, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum385 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum385 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum385 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59802, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum386 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum386 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum386 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59803, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143605) =
      [(59801, 2), (59802, 2), (59803, 2)])

/-- Fully split scalar CSR row 143606, above 746989. -/
theorem row_143606 : ordinaryPi (FullData.A.row (143606 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 746989) := ⟨Elkies28.K28Z012.datum393.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143606 : Fin 149155) 746989
    Elkies28.K28Z012.datum393.translatedRoot Elkies28.K28Z012.datum394.translatedRoot Elkies28.K28Z012.datum395.translatedRoot
    Elkies28.K28Z012.datum393.exponent Elkies28.K28Z012.datum394.exponent Elkies28.K28Z012.datum395.exponent
    Elkies28.K28Z012.datum393.root Elkies28.K28Z012.datum394.root Elkies28.K28Z012.datum395.root
    59810 59811 59812
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum393 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum393 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum393 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59810, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum394 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum394 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum394 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59811, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum395 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum395 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum395 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59812, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143606) =
      [(59810, 2), (59811, 2), (59812, 2)])

/-- Fully split scalar CSR row 143607, above 747107. -/
theorem row_143607 : ordinaryPi (FullData.A.row (143607 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 747107) := ⟨Elkies28.K28Z012.datum398.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143607 : Fin 149155) 747107
    Elkies28.K28Z012.datum398.translatedRoot Elkies28.K28Z012.datum399.translatedRoot Elkies28.K28Z012.datum400.translatedRoot
    Elkies28.K28Z012.datum398.exponent Elkies28.K28Z012.datum399.exponent Elkies28.K28Z012.datum400.exponent
    Elkies28.K28Z012.datum398.root Elkies28.K28Z012.datum399.root Elkies28.K28Z012.datum400.root
    59815 59816 59817
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum398 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum398 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum398 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59815, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum399 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum399 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum399 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59816, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum400 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum400 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum400 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum400 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum400 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59817, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143607) =
      [(59815, 2), (59816, 2), (59817, 2)])

/-- Fully split scalar CSR row 143608, above 747203. -/
theorem row_143608 : ordinaryPi (FullData.A.row (143608 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 747203) := ⟨Elkies28.K28Z012.datum405.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143608 : Fin 149155) 747203
    Elkies28.K28Z012.datum405.translatedRoot Elkies28.K28Z012.datum406.translatedRoot Elkies28.K28Z012.datum407.translatedRoot
    Elkies28.K28Z012.datum405.exponent Elkies28.K28Z012.datum406.exponent Elkies28.K28Z012.datum407.exponent
    Elkies28.K28Z012.datum405.root Elkies28.K28Z012.datum406.root Elkies28.K28Z012.datum407.root
    59822 59823 59824
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum405 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum405 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum405 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum405 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum405 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59822, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum406 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum406 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum406 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum406 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum406 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59823, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum407 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum407 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum407 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum407 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum407 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59824, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143608) =
      [(59822, 2), (59823, 2), (59824, 2)])

/-- Fully split scalar CSR row 143609, above 747259. -/
theorem row_143609 : ordinaryPi (FullData.A.row (143609 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 747259) := ⟨Elkies28.K28Z012.datum410.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143609 : Fin 149155) 747259
    Elkies28.K28Z012.datum410.translatedRoot Elkies28.K28Z012.datum411.translatedRoot Elkies28.K28Z012.datum412.translatedRoot
    Elkies28.K28Z012.datum410.exponent Elkies28.K28Z012.datum411.exponent Elkies28.K28Z012.datum412.exponent
    Elkies28.K28Z012.datum410.root Elkies28.K28Z012.datum411.root Elkies28.K28Z012.datum412.root
    59827 59828 59829
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum410 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum410 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum410 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum410 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum410 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59827, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum411 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum411 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum411 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum411 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum411 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59828, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum412 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum412 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum412 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum412 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum412 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59829, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143609) =
      [(59827, 2), (59828, 2), (59829, 2)])

/-- Fully split scalar CSR row 143610, above 747287. -/
theorem row_143610 : ordinaryPi (FullData.A.row (143610 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 747287) := ⟨Elkies28.K28Z012.datum413.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143610 : Fin 149155) 747287
    Elkies28.K28Z012.datum413.translatedRoot Elkies28.K28Z012.datum414.translatedRoot Elkies28.K28Z012.datum415.translatedRoot
    Elkies28.K28Z012.datum413.exponent Elkies28.K28Z012.datum414.exponent Elkies28.K28Z012.datum415.exponent
    Elkies28.K28Z012.datum413.root Elkies28.K28Z012.datum414.root Elkies28.K28Z012.datum415.root
    59830 59831 59832
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum413 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum413 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum413 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum413 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum413 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59830, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum414 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum414 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum414 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum414 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum414 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59831, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum415 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum415 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum415 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum415 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum415 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59832, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143610) =
      [(59830, 2), (59831, 2), (59832, 2)])

/-- Fully split scalar CSR row 143611, above 747619. -/
theorem row_143611 : ordinaryPi (FullData.A.row (143611 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 747619) := ⟨Elkies28.K28Z012.datum431.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143611 : Fin 149155) 747619
    Elkies28.K28Z012.datum431.translatedRoot Elkies28.K28Z012.datum432.translatedRoot Elkies28.K28Z012.datum433.translatedRoot
    Elkies28.K28Z012.datum431.exponent Elkies28.K28Z012.datum432.exponent Elkies28.K28Z012.datum433.exponent
    Elkies28.K28Z012.datum431.root Elkies28.K28Z012.datum432.root Elkies28.K28Z012.datum433.root
    59848 59849 59850
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum431 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum431 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum431 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum431 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum431 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59848, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum432 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum432 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum432 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum432 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum432 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum433 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum433 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum433 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum433 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum433 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59850, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143611) =
      [(59848, 2), (59849, 2), (59850, 2)])

/-- Fully split scalar CSR row 143612, above 747673. -/
theorem row_143612 : ordinaryPi (FullData.A.row (143612 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 747673) := ⟨Elkies28.K28Z012.datum434.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143612 : Fin 149155) 747673
    Elkies28.K28Z012.datum434.translatedRoot Elkies28.K28Z012.datum435.translatedRoot Elkies28.K28Z012.datum436.translatedRoot
    Elkies28.K28Z012.datum434.exponent Elkies28.K28Z012.datum435.exponent Elkies28.K28Z012.datum436.exponent
    Elkies28.K28Z012.datum434.root Elkies28.K28Z012.datum435.root Elkies28.K28Z012.datum436.root
    59851 59852 59853
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum434 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum434 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum434 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum434 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum434 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59851, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum435 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum435 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum435 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum435 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum435 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59852, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum436 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum436 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum436 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum436 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum436 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59853, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143612) =
      [(59851, 2), (59852, 2), (59853, 2)])

/-- Fully split scalar CSR row 143613, above 747811. -/
theorem row_143613 : ordinaryPi (FullData.A.row (143613 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 747811) := ⟨Elkies28.K28Z012.datum441.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143613 : Fin 149155) 747811
    Elkies28.K28Z012.datum441.translatedRoot Elkies28.K28Z012.datum442.translatedRoot Elkies28.K28Z012.datum443.translatedRoot
    Elkies28.K28Z012.datum441.exponent Elkies28.K28Z012.datum442.exponent Elkies28.K28Z012.datum443.exponent
    Elkies28.K28Z012.datum441.root Elkies28.K28Z012.datum442.root Elkies28.K28Z012.datum443.root
    59858 59859 59860
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum441 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum441 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum441 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum441 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum441 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum442 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum442 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum442 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum442 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum442 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59859, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum443 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum443 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum443 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum443 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum443 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59860, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143613) =
      [(59858, 2), (59859, 2), (59860, 2)])

/-- Fully split scalar CSR row 143614, above 747827. -/
theorem row_143614 : ordinaryPi (FullData.A.row (143614 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 747827) := ⟨Elkies28.K28Z012.datum444.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143614 : Fin 149155) 747827
    Elkies28.K28Z012.datum444.translatedRoot Elkies28.K28Z012.datum445.translatedRoot Elkies28.K28Z012.datum446.translatedRoot
    Elkies28.K28Z012.datum444.exponent Elkies28.K28Z012.datum445.exponent Elkies28.K28Z012.datum446.exponent
    Elkies28.K28Z012.datum444.root Elkies28.K28Z012.datum445.root Elkies28.K28Z012.datum446.root
    59861 59862 59863
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum444 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum444 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum444 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum444 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum444 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59861, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum445 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum445 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum445 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum445 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum445 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59862, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum446 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum446 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum446 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum446 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum446 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59863, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143614) =
      [(59861, 2), (59862, 2), (59863, 2)])

/-- Fully split scalar CSR row 143615, above 747919. -/
theorem row_143615 : ordinaryPi (FullData.A.row (143615 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 747919) := ⟨Elkies28.K28Z012.datum451.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143615 : Fin 149155) 747919
    Elkies28.K28Z012.datum451.translatedRoot Elkies28.K28Z012.datum452.translatedRoot Elkies28.K28Z012.datum453.translatedRoot
    Elkies28.K28Z012.datum451.exponent Elkies28.K28Z012.datum452.exponent Elkies28.K28Z012.datum453.exponent
    Elkies28.K28Z012.datum451.root Elkies28.K28Z012.datum452.root Elkies28.K28Z012.datum453.root
    59868 59869 59870
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum451 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum451 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum451 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum451 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum451 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59868, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum452 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum452 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum452 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum452 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum452 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59869, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum453 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum453 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum453 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum453 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum453 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59870, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143615) =
      [(59868, 2), (59869, 2), (59870, 2)])

/-- Fully split scalar CSR row 143616, above 747979. -/
theorem row_143616 : ordinaryPi (FullData.A.row (143616 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 747979) := ⟨Elkies28.K28Z012.datum455.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143616 : Fin 149155) 747979
    Elkies28.K28Z012.datum455.translatedRoot Elkies28.K28Z012.datum456.translatedRoot Elkies28.K28Z012.datum457.translatedRoot
    Elkies28.K28Z012.datum455.exponent Elkies28.K28Z012.datum456.exponent Elkies28.K28Z012.datum457.exponent
    Elkies28.K28Z012.datum455.root Elkies28.K28Z012.datum456.root Elkies28.K28Z012.datum457.root
    59872 59873 59874
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum455 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum455 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum455 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum455 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum455 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59872, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum456 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum456 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum456 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum456 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum456 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59873, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum457 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum457 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum457 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum457 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum457 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59874, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143616) =
      [(59872, 2), (59873, 2), (59874, 2)])

/-- Fully split scalar CSR row 143617, above 748019. -/
theorem row_143617 : ordinaryPi (FullData.A.row (143617 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 748019) := ⟨Elkies28.K28Z012.datum458.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143617 : Fin 149155) 748019
    Elkies28.K28Z012.datum458.translatedRoot Elkies28.K28Z012.datum459.translatedRoot Elkies28.K28Z012.datum460.translatedRoot
    Elkies28.K28Z012.datum458.exponent Elkies28.K28Z012.datum459.exponent Elkies28.K28Z012.datum460.exponent
    Elkies28.K28Z012.datum458.root Elkies28.K28Z012.datum459.root Elkies28.K28Z012.datum460.root
    59875 59876 59877
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum458 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum458 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum458 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum458 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum458 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59875, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum459 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum459 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum459 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum459 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum459 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59876, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum460 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum460 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum460 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum460 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum460 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59877, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143617) =
      [(59875, 2), (59876, 2), (59877, 2)])

/-- Fully split scalar CSR row 143618, above 748471. -/
theorem row_143618 : ordinaryPi (FullData.A.row (143618 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 748471) := ⟨Elkies28.K28Z012.datum477.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143618 : Fin 149155) 748471
    Elkies28.K28Z012.datum477.translatedRoot Elkies28.K28Z012.datum478.translatedRoot Elkies28.K28Z012.datum479.translatedRoot
    Elkies28.K28Z012.datum477.exponent Elkies28.K28Z012.datum478.exponent Elkies28.K28Z012.datum479.exponent
    Elkies28.K28Z012.datum477.root Elkies28.K28Z012.datum478.root Elkies28.K28Z012.datum479.root
    59894 59895 59896
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum477 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum477 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum477 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum477 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum477 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59894, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum478 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum478 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum478 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum478 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum478 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59895, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum479 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum479 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum479 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum479 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum479 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59896, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143618) =
      [(59894, 2), (59895, 2), (59896, 2)])

/-- Fully split scalar CSR row 143619, above 748711. -/
theorem row_143619 : ordinaryPi (FullData.A.row (143619 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 748711) := ⟨Elkies28.K28Z012.datum490.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143619 : Fin 149155) 748711
    Elkies28.K28Z012.datum490.translatedRoot Elkies28.K28Z012.datum491.translatedRoot Elkies28.K28Z012.datum492.translatedRoot
    Elkies28.K28Z012.datum490.exponent Elkies28.K28Z012.datum491.exponent Elkies28.K28Z012.datum492.exponent
    Elkies28.K28Z012.datum490.root Elkies28.K28Z012.datum491.root Elkies28.K28Z012.datum492.root
    59907 59908 59909
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum490 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum490 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum490 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum490 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum490 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59907, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum491 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum491 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum491 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum491 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum491 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59908, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum492 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum492 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum492 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum492 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum492 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59909, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143619) =
      [(59907, 2), (59908, 2), (59909, 2)])

/-- Fully split scalar CSR row 143620, above 748717. -/
theorem row_143620 : ordinaryPi (FullData.A.row (143620 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 748717) := ⟨Elkies28.K28Z012.datum493.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143620 : Fin 149155) 748717
    Elkies28.K28Z012.datum493.translatedRoot Elkies28.K28Z012.datum494.translatedRoot Elkies28.K28Z012.datum495.translatedRoot
    Elkies28.K28Z012.datum493.exponent Elkies28.K28Z012.datum494.exponent Elkies28.K28Z012.datum495.exponent
    Elkies28.K28Z012.datum493.root Elkies28.K28Z012.datum494.root Elkies28.K28Z012.datum495.root
    59910 59911 59912
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum493 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum493 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum493 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum493 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum493 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59910, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum494 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum494 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum494 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum494 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum494 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59911, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum495 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum495 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum495 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum495 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum495 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59912, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143620) =
      [(59910, 2), (59911, 2), (59912, 2)])

/-- Fully split scalar CSR row 143621, above 748723. -/
theorem row_143621 : ordinaryPi (FullData.A.row (143621 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 748723) := ⟨Elkies28.K28Z012.datum496.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143621 : Fin 149155) 748723
    Elkies28.K28Z012.datum496.translatedRoot Elkies28.K28Z012.datum497.translatedRoot Elkies28.K28Z012.datum498.translatedRoot
    Elkies28.K28Z012.datum496.exponent Elkies28.K28Z012.datum497.exponent Elkies28.K28Z012.datum498.exponent
    Elkies28.K28Z012.datum496.root Elkies28.K28Z012.datum497.root Elkies28.K28Z012.datum498.root
    59913 59914 59915
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum496 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum496 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum496 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum496 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum496 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59913, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum497 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum497 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum497 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum497 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum497 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59914, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum498 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum498 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum498 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum498 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum498 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59915, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143621) =
      [(59913, 2), (59914, 2), (59915, 2)])

/-- Fully split scalar CSR row 143622, above 748801. -/
theorem row_143622 : ordinaryPi (FullData.A.row (143622 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 748801) := ⟨Elkies28.K28Z012.datum501.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143622 : Fin 149155) 748801
    Elkies28.K28Z012.datum501.translatedRoot Elkies28.K28Z012.datum502.translatedRoot Elkies28.K28Z012.datum503.translatedRoot
    Elkies28.K28Z012.datum501.exponent Elkies28.K28Z012.datum502.exponent Elkies28.K28Z012.datum503.exponent
    Elkies28.K28Z012.datum501.root Elkies28.K28Z012.datum502.root Elkies28.K28Z012.datum503.root
    59918 59919 59920
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum501 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum501 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum501 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum501 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum501 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59918, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum502 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum502 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum502 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum502 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum502 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59919, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum503 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum503 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum503 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum503 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum503 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59920, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143622) =
      [(59918, 2), (59919, 2), (59920, 2)])

/-- Fully split scalar CSR row 143623, above 748823. -/
theorem row_143623 : ordinaryPi (FullData.A.row (143623 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 748823) := ⟨Elkies28.K28Z012.datum506.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143623 : Fin 149155) 748823
    Elkies28.K28Z012.datum506.translatedRoot Elkies28.K28Z012.datum507.translatedRoot Elkies28.K28Z012.datum508.translatedRoot
    Elkies28.K28Z012.datum506.exponent Elkies28.K28Z012.datum507.exponent Elkies28.K28Z012.datum508.exponent
    Elkies28.K28Z012.datum506.root Elkies28.K28Z012.datum507.root Elkies28.K28Z012.datum508.root
    59923 59924 59925
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum506 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum506 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum506 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum506 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum506 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59923, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum507 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum507 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum507 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum507 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum507 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59924, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum508 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum508 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum508 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum508 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum508 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59925, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143623) =
      [(59923, 2), (59924, 2), (59925, 2)])

/-- Fully split scalar CSR row 143624, above 748981. -/
theorem row_143624 : ordinaryPi (FullData.A.row (143624 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 748981) := ⟨Elkies28.K28Z012.datum515.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143624 : Fin 149155) 748981
    Elkies28.K28Z012.datum515.translatedRoot Elkies28.K28Z012.datum516.translatedRoot Elkies28.K28Z012.datum517.translatedRoot
    Elkies28.K28Z012.datum515.exponent Elkies28.K28Z012.datum516.exponent Elkies28.K28Z012.datum517.exponent
    Elkies28.K28Z012.datum515.root Elkies28.K28Z012.datum516.root Elkies28.K28Z012.datum517.root
    59932 59933 59934
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum515 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum515 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum515 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum515 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum515 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59932, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum516 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum516 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum516 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum516 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum516 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59933, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum517 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum517 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum517 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum517 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum517 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59934, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143624) =
      [(59932, 2), (59933, 2), (59934, 2)])

/-- Fully split scalar CSR row 143625, above 749149. -/
theorem row_143625 : ordinaryPi (FullData.A.row (143625 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 749149) := ⟨Elkies28.K28Z012.datum525.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143625 : Fin 149155) 749149
    Elkies28.K28Z012.datum525.translatedRoot Elkies28.K28Z012.datum526.translatedRoot Elkies28.K28Z012.datum527.translatedRoot
    Elkies28.K28Z012.datum525.exponent Elkies28.K28Z012.datum526.exponent Elkies28.K28Z012.datum527.exponent
    Elkies28.K28Z012.datum525.root Elkies28.K28Z012.datum526.root Elkies28.K28Z012.datum527.root
    59942 59943 59944
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum525 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum525 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum525 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum525 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum525 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59942, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum526 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum526 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum526 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum526 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum526 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59943, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum527 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum527 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum527 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum527 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum527 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59944, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143625) =
      [(59942, 2), (59943, 2), (59944, 2)])

/-- Fully split scalar CSR row 143626, above 749171. -/
theorem row_143626 : ordinaryPi (FullData.A.row (143626 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 749171) := ⟨Elkies28.K28Z012.datum530.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143626 : Fin 149155) 749171
    Elkies28.K28Z012.datum530.translatedRoot Elkies28.K28Z012.datum531.translatedRoot Elkies28.K28Z012.datum532.translatedRoot
    Elkies28.K28Z012.datum530.exponent Elkies28.K28Z012.datum531.exponent Elkies28.K28Z012.datum532.exponent
    Elkies28.K28Z012.datum530.root Elkies28.K28Z012.datum531.root Elkies28.K28Z012.datum532.root
    59947 59948 59949
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum530 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum530 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum530 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum530 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum530 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59947, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum531 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum531 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum531 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum531 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum531 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59948, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum532 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum532 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum532 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum532 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum532 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59949, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143626) =
      [(59947, 2), (59948, 2), (59949, 2)])

/-- Fully split scalar CSR row 143627, above 749267. -/
theorem row_143627 : ordinaryPi (FullData.A.row (143627 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 749267) := ⟨Elkies28.K28Z012.datum537.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143627 : Fin 149155) 749267
    Elkies28.K28Z012.datum537.translatedRoot Elkies28.K28Z012.datum538.translatedRoot Elkies28.K28Z012.datum539.translatedRoot
    Elkies28.K28Z012.datum537.exponent Elkies28.K28Z012.datum538.exponent Elkies28.K28Z012.datum539.exponent
    Elkies28.K28Z012.datum537.root Elkies28.K28Z012.datum538.root Elkies28.K28Z012.datum539.root
    59954 59955 59956
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum537 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum537 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum537 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum537 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum537 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59954, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum538 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum538 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum538 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum538 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum538 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59955, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum539 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum539 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum539 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum539 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum539 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59956, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143627) =
      [(59954, 2), (59955, 2), (59956, 2)])

/-- Fully split scalar CSR row 143628, above 749339. -/
theorem row_143628 : ordinaryPi (FullData.A.row (143628 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 749339) := ⟨Elkies28.K28Z012.datum544.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143628 : Fin 149155) 749339
    Elkies28.K28Z012.datum544.translatedRoot Elkies28.K28Z012.datum545.translatedRoot Elkies28.K28Z012.datum546.translatedRoot
    Elkies28.K28Z012.datum544.exponent Elkies28.K28Z012.datum545.exponent Elkies28.K28Z012.datum546.exponent
    Elkies28.K28Z012.datum544.root Elkies28.K28Z012.datum545.root Elkies28.K28Z012.datum546.root
    59961 59962 59963
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum544 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum544 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum544 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum544 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum544 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59961, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum545 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum545 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum545 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum545 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum545 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59962, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum546 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum546 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum546 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum546 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum546 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59963, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143628) =
      [(59961, 2), (59962, 2), (59963, 2)])

/-- Fully split scalar CSR row 143629, above 749557. -/
theorem row_143629 : ordinaryPi (FullData.A.row (143629 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 749557) := ⟨Elkies28.K28Z012.datum555.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143629 : Fin 149155) 749557
    Elkies28.K28Z012.datum555.translatedRoot Elkies28.K28Z012.datum556.translatedRoot Elkies28.K28Z012.datum557.translatedRoot
    Elkies28.K28Z012.datum555.exponent Elkies28.K28Z012.datum556.exponent Elkies28.K28Z012.datum557.exponent
    Elkies28.K28Z012.datum555.root Elkies28.K28Z012.datum556.root Elkies28.K28Z012.datum557.root
    59972 59973 59974
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum555 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum555 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum555 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum555 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum555 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59972, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum556 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum556 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum556 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum556 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum556 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59973, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum557 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum557 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum557 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum557 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum557 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59974, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143629) =
      [(59972, 2), (59973, 2), (59974, 2)])

/-- Fully split scalar CSR row 143630, above 749653. -/
theorem row_143630 : ordinaryPi (FullData.A.row (143630 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 749653) := ⟨Elkies28.K28Z012.datum559.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143630 : Fin 149155) 749653
    Elkies28.K28Z012.datum559.translatedRoot Elkies28.K28Z012.datum560.translatedRoot Elkies28.K28Z012.datum561.translatedRoot
    Elkies28.K28Z012.datum559.exponent Elkies28.K28Z012.datum560.exponent Elkies28.K28Z012.datum561.exponent
    Elkies28.K28Z012.datum559.root Elkies28.K28Z012.datum560.root Elkies28.K28Z012.datum561.root
    59976 59977 59978
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum559 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum559 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum559 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum559 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum559 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59976, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum560 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum560 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum560 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum560 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum560 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59977, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum561 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum561 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum561 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum561 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum561 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59978, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143630) =
      [(59976, 2), (59977, 2), (59978, 2)])

/-- Fully split scalar CSR row 143631, above 749851. -/
theorem row_143631 : ordinaryPi (FullData.A.row (143631 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 749851) := ⟨Elkies28.K28Z012.datum570.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143631 : Fin 149155) 749851
    Elkies28.K28Z012.datum570.translatedRoot Elkies28.K28Z012.datum571.translatedRoot Elkies28.K28Z012.datum572.translatedRoot
    Elkies28.K28Z012.datum570.exponent Elkies28.K28Z012.datum571.exponent Elkies28.K28Z012.datum572.exponent
    Elkies28.K28Z012.datum570.root Elkies28.K28Z012.datum571.root Elkies28.K28Z012.datum572.root
    59987 59988 59989
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum570 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum570 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum570 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum570 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum570 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59987, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum571 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum571 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum571 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum571 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum571 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum572 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum572 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum572 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum572 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum572 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59989, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143631) =
      [(59987, 2), (59988, 2), (59989, 2)])

/-- Fully split scalar CSR row 143632, above 749941. -/
theorem row_143632 : ordinaryPi (FullData.A.row (143632 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 749941) := ⟨Elkies28.K28Z012.datum576.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143632 : Fin 149155) 749941
    Elkies28.K28Z012.datum576.translatedRoot Elkies28.K28Z012.datum577.translatedRoot Elkies28.K28Z012.datum578.translatedRoot
    Elkies28.K28Z012.datum576.exponent Elkies28.K28Z012.datum577.exponent Elkies28.K28Z012.datum578.exponent
    Elkies28.K28Z012.datum576.root Elkies28.K28Z012.datum577.root Elkies28.K28Z012.datum578.root
    59993 59994 59995
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum576 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum576 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum576 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum576 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum576 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59993, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum577 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum577 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum577 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum577 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum577 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59994, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum578 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum578 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum578 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum578 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum578 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59995, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143632) =
      [(59993, 2), (59994, 2), (59995, 2)])

/-- Fully split scalar CSR row 143633, above 750077. -/
theorem row_143633 : ordinaryPi (FullData.A.row (143633 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 750077) := ⟨Elkies28.K28Z012.datum582.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143633 : Fin 149155) 750077
    Elkies28.K28Z012.datum582.translatedRoot Elkies28.K28Z012.datum583.translatedRoot Elkies28.K28Z012.datum584.translatedRoot
    Elkies28.K28Z012.datum582.exponent Elkies28.K28Z012.datum583.exponent Elkies28.K28Z012.datum584.exponent
    Elkies28.K28Z012.datum582.root Elkies28.K28Z012.datum583.root Elkies28.K28Z012.datum584.root
    59999 60000 60001
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum582 ∈ Elkies28.K28C299.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum582 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum582 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum582 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum582 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59999, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum583 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum583 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum583 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum583 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum583 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60000, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum584 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum584 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum584 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum584 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum584 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60001, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143633) =
      [(59999, 2), (60000, 2), (60001, 2)])

/-- Fully split scalar CSR row 143634, above 750223. -/
theorem row_143634 : ordinaryPi (FullData.A.row (143634 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 750223) := ⟨Elkies28.K28Z012.datum595.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143634 : Fin 149155) 750223
    Elkies28.K28Z012.datum595.translatedRoot Elkies28.K28Z012.datum596.translatedRoot Elkies28.K28Z012.datum597.translatedRoot
    Elkies28.K28Z012.datum595.exponent Elkies28.K28Z012.datum596.exponent Elkies28.K28Z012.datum597.exponent
    Elkies28.K28Z012.datum595.root Elkies28.K28Z012.datum596.root Elkies28.K28Z012.datum597.root
    60012 60013 60014
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum595 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum595 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum595 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum595 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum595 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60012, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum596 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum596 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum596 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum596 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum596 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60013, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum597 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum597 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum597 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum597 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum597 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60014, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143634) =
      [(60012, 2), (60013, 2), (60014, 2)])

/-- Fully split scalar CSR row 143635, above 750383. -/
theorem row_143635 : ordinaryPi (FullData.A.row (143635 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 750383) := ⟨Elkies28.K28Z012.datum601.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143635 : Fin 149155) 750383
    Elkies28.K28Z012.datum601.translatedRoot Elkies28.K28Z012.datum602.translatedRoot Elkies28.K28Z012.datum603.translatedRoot
    Elkies28.K28Z012.datum601.exponent Elkies28.K28Z012.datum602.exponent Elkies28.K28Z012.datum603.exponent
    Elkies28.K28Z012.datum601.root Elkies28.K28Z012.datum602.root Elkies28.K28Z012.datum603.root
    60018 60019 60020
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum601 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum601 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum601 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum601 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum601 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60018, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum602 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum602 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum602 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum602 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum602 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60019, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum603 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum603 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum603 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum603 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum603 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60020, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143635) =
      [(60018, 2), (60019, 2), (60020, 2)])

/-- Fully split scalar CSR row 143636, above 750437. -/
theorem row_143636 : ordinaryPi (FullData.A.row (143636 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 750437) := ⟨Elkies28.K28Z012.datum606.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143636 : Fin 149155) 750437
    Elkies28.K28Z012.datum606.translatedRoot Elkies28.K28Z012.datum607.translatedRoot Elkies28.K28Z012.datum608.translatedRoot
    Elkies28.K28Z012.datum606.exponent Elkies28.K28Z012.datum607.exponent Elkies28.K28Z012.datum608.exponent
    Elkies28.K28Z012.datum606.root Elkies28.K28Z012.datum607.root Elkies28.K28Z012.datum608.root
    60023 60024 60025
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum606 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum606 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum606 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum606 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum606 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60023, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum607 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum607 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum607 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum607 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum607 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60024, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum608 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum608 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum608 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum608 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum608 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60025, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143636) =
      [(60023, 2), (60024, 2), (60025, 2)])

/-- Fully split scalar CSR row 143637, above 750571. -/
theorem row_143637 : ordinaryPi (FullData.A.row (143637 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 750571) := ⟨Elkies28.K28Z012.datum615.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143637 : Fin 149155) 750571
    Elkies28.K28Z012.datum615.translatedRoot Elkies28.K28Z012.datum616.translatedRoot Elkies28.K28Z012.datum617.translatedRoot
    Elkies28.K28Z012.datum615.exponent Elkies28.K28Z012.datum616.exponent Elkies28.K28Z012.datum617.exponent
    Elkies28.K28Z012.datum615.root Elkies28.K28Z012.datum616.root Elkies28.K28Z012.datum617.root
    60032 60033 60034
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum615 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum615 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum615 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum615 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum615 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60032, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum616 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum616 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum616 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum616 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum616 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum617 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum617 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum617 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum617 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum617 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60034, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143637) =
      [(60032, 2), (60033, 2), (60034, 2)])

/-- Fully split scalar CSR row 143638, above 750613. -/
theorem row_143638 : ordinaryPi (FullData.A.row (143638 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 750613) := ⟨Elkies28.K28Z012.datum618.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143638 : Fin 149155) 750613
    Elkies28.K28Z012.datum618.translatedRoot Elkies28.K28Z012.datum619.translatedRoot Elkies28.K28Z012.datum620.translatedRoot
    Elkies28.K28Z012.datum618.exponent Elkies28.K28Z012.datum619.exponent Elkies28.K28Z012.datum620.exponent
    Elkies28.K28Z012.datum618.root Elkies28.K28Z012.datum619.root Elkies28.K28Z012.datum620.root
    60035 60036 60037
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum618 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum618 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum618 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum618 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum618 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60035, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum619 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum619 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum619 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum619 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum619 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60036, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum620 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum620 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum620 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum620 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum620 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60037, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143638) =
      [(60035, 2), (60036, 2), (60037, 2)])

/-- Fully split scalar CSR row 143639, above 750653. -/
theorem row_143639 : ordinaryPi (FullData.A.row (143639 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 750653) := ⟨Elkies28.K28Z012.datum622.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143639 : Fin 149155) 750653
    Elkies28.K28Z012.datum622.translatedRoot Elkies28.K28Z012.datum623.translatedRoot Elkies28.K28Z012.datum624.translatedRoot
    Elkies28.K28Z012.datum622.exponent Elkies28.K28Z012.datum623.exponent Elkies28.K28Z012.datum624.exponent
    Elkies28.K28Z012.datum622.root Elkies28.K28Z012.datum623.root Elkies28.K28Z012.datum624.root
    60039 60040 60041
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum622 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum622 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum622 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum622 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum622 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60039, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum623 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum623 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum623 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum623 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum623 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60040, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum624 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum624 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum624 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum624 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum624 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60041, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143639) =
      [(60039, 2), (60040, 2), (60041, 2)])

/-- Fully split scalar CSR row 143640, above 750749. -/
theorem row_143640 : ordinaryPi (FullData.A.row (143640 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 750749) := ⟨Elkies28.K28Z012.datum631.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143640 : Fin 149155) 750749
    Elkies28.K28Z012.datum631.translatedRoot Elkies28.K28Z012.datum632.translatedRoot Elkies28.K28Z012.datum633.translatedRoot
    Elkies28.K28Z012.datum631.exponent Elkies28.K28Z012.datum632.exponent Elkies28.K28Z012.datum633.exponent
    Elkies28.K28Z012.datum631.root Elkies28.K28Z012.datum632.root Elkies28.K28Z012.datum633.root
    60048 60049 60050
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum631 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum631 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum631 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum631 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum631 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60048, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum632 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum632 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum632 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum632 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum632 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60049, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum633 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum633 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum633 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum633 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum633 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60050, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143640) =
      [(60048, 2), (60049, 2), (60050, 2)])

/-- Fully split scalar CSR row 143641, above 750787. -/
theorem row_143641 : ordinaryPi (FullData.A.row (143641 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 750787) := ⟨Elkies28.K28Z012.datum634.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143641 : Fin 149155) 750787
    Elkies28.K28Z012.datum634.translatedRoot Elkies28.K28Z012.datum635.translatedRoot Elkies28.K28Z012.datum636.translatedRoot
    Elkies28.K28Z012.datum634.exponent Elkies28.K28Z012.datum635.exponent Elkies28.K28Z012.datum636.exponent
    Elkies28.K28Z012.datum634.root Elkies28.K28Z012.datum635.root Elkies28.K28Z012.datum636.root
    60051 60052 60053
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum634 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum634 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum634 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum634 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum634 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60051, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum635 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum635 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum635 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum635 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum635 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60052, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum636 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum636 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum636 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum636 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum636 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60053, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143641) =
      [(60051, 2), (60052, 2), (60053, 2)])

/-- Fully split scalar CSR row 143642, above 750829. -/
theorem row_143642 : ordinaryPi (FullData.A.row (143642 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 750829) := ⟨Elkies28.K28Z012.datum641.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143642 : Fin 149155) 750829
    Elkies28.K28Z012.datum641.translatedRoot Elkies28.K28Z012.datum642.translatedRoot Elkies28.K28Z012.datum643.translatedRoot
    Elkies28.K28Z012.datum641.exponent Elkies28.K28Z012.datum642.exponent Elkies28.K28Z012.datum643.exponent
    Elkies28.K28Z012.datum641.root Elkies28.K28Z012.datum642.root Elkies28.K28Z012.datum643.root
    60058 60059 60060
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum641 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum641 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum641 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum641 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum641 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60058, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum642 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum642 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum642 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum642 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum642 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60059, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum643 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum643 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum643 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum643 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum643 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60060, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143642) =
      [(60058, 2), (60059, 2), (60060, 2)])

/-- Fully split scalar CSR row 143643, above 750983. -/
theorem row_143643 : ordinaryPi (FullData.A.row (143643 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 750983) := ⟨Elkies28.K28Z012.datum649.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143643 : Fin 149155) 750983
    Elkies28.K28Z012.datum649.translatedRoot Elkies28.K28Z012.datum650.translatedRoot Elkies28.K28Z012.datum651.translatedRoot
    Elkies28.K28Z012.datum649.exponent Elkies28.K28Z012.datum650.exponent Elkies28.K28Z012.datum651.exponent
    Elkies28.K28Z012.datum649.root Elkies28.K28Z012.datum650.root Elkies28.K28Z012.datum651.root
    60066 60067 60068
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum649 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum649 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum649 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum649 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum649 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60066, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum650 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum650 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum650 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum650 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum650 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60067, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum651 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum651 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum651 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum651 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum651 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60068, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143643) =
      [(60066, 2), (60067, 2), (60068, 2)])

/-- Fully split scalar CSR row 143644, above 751061. -/
theorem row_143644 : ordinaryPi (FullData.A.row (143644 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 751061) := ⟨Elkies28.K28Z012.datum656.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143644 : Fin 149155) 751061
    Elkies28.K28Z012.datum656.translatedRoot Elkies28.K28Z012.datum657.translatedRoot Elkies28.K28Z012.datum658.translatedRoot
    Elkies28.K28Z012.datum656.exponent Elkies28.K28Z012.datum657.exponent Elkies28.K28Z012.datum658.exponent
    Elkies28.K28Z012.datum656.root Elkies28.K28Z012.datum657.root Elkies28.K28Z012.datum658.root
    60073 60074 60075
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum656 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum656 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum656 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum656 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum656 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60073, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum657 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum657 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum657 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum657 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum657 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60074, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum658 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum658 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum658 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum658 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum658 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60075, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143644) =
      [(60073, 2), (60074, 2), (60075, 2)])

/-- Fully split scalar CSR row 143645, above 751123. -/
theorem row_143645 : ordinaryPi (FullData.A.row (143645 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 751123) := ⟨Elkies28.K28Z012.datum660.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143645 : Fin 149155) 751123
    Elkies28.K28Z012.datum660.translatedRoot Elkies28.K28Z012.datum661.translatedRoot Elkies28.K28Z012.datum662.translatedRoot
    Elkies28.K28Z012.datum660.exponent Elkies28.K28Z012.datum661.exponent Elkies28.K28Z012.datum662.exponent
    Elkies28.K28Z012.datum660.root Elkies28.K28Z012.datum661.root Elkies28.K28Z012.datum662.root
    60077 60078 60079
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum660 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum660 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum660 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum660 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum660 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60077, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum661 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum661 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum661 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum661 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum661 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60078, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum662 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum662 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum662 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum662 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum662 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60079, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143645) =
      [(60077, 2), (60078, 2), (60079, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
