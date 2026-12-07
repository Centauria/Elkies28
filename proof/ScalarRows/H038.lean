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
/-- Fully split scalar CSR row 137446, above 258539. -/
theorem row_137446 : ordinaryPi (FullData.A.row (137446 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 258539) := ⟨Elkies28.K28Q013.datum105.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137446 : Fin 149155) 258539
    Elkies28.K28Q013.datum105.translatedRoot Elkies28.K28Q013.datum106.translatedRoot Elkies28.K28Q013.datum107.translatedRoot
    Elkies28.K28Q013.datum105.exponent Elkies28.K28Q013.datum106.exponent Elkies28.K28Q013.datum107.exponent
    Elkies28.K28Q013.datum105.root Elkies28.K28Q013.datum106.root Elkies28.K28Q013.datum107.root
    22722 22723 22724
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum105 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum105 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum105 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22722, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum106 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum106 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum106 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22723, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum107 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum107 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum107 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22724, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137446) =
      [(22722, 2), (22723, 2), (22724, 2)])

/-- Fully split scalar CSR row 137447, above 258551. -/
theorem row_137447 : ordinaryPi (FullData.A.row (137447 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 258551) := ⟨Elkies28.K28Q013.datum108.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137447 : Fin 149155) 258551
    Elkies28.K28Q013.datum108.translatedRoot Elkies28.K28Q013.datum109.translatedRoot Elkies28.K28Q013.datum110.translatedRoot
    Elkies28.K28Q013.datum108.exponent Elkies28.K28Q013.datum109.exponent Elkies28.K28Q013.datum110.exponent
    Elkies28.K28Q013.datum108.root Elkies28.K28Q013.datum109.root Elkies28.K28Q013.datum110.root
    22725 22726 22727
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum108 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum108 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum108 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum109 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum109 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum109 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22726, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum110 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum110 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum110 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22727, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137447) =
      [(22725, 2), (22726, 2), (22727, 2)])

/-- Fully split scalar CSR row 137448, above 258607. -/
theorem row_137448 : ordinaryPi (FullData.A.row (137448 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 258607) := ⟨Elkies28.K28Q013.datum112.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137448 : Fin 149155) 258607
    Elkies28.K28Q013.datum112.translatedRoot Elkies28.K28Q013.datum113.translatedRoot Elkies28.K28Q013.datum114.translatedRoot
    Elkies28.K28Q013.datum112.exponent Elkies28.K28Q013.datum113.exponent Elkies28.K28Q013.datum114.exponent
    Elkies28.K28Q013.datum112.root Elkies28.K28Q013.datum113.root Elkies28.K28Q013.datum114.root
    22729 22730 22731
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum112 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum112 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum112 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22729, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum113 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum113 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum113 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22730, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum114 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum114 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum114 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22731, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137448) =
      [(22729, 2), (22730, 2), (22731, 2)])

/-- Fully split scalar CSR row 137449, above 258611. -/
theorem row_137449 : ordinaryPi (FullData.A.row (137449 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 258611) := ⟨Elkies28.K28Q013.datum115.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137449 : Fin 149155) 258611
    Elkies28.K28Q013.datum115.translatedRoot Elkies28.K28Q013.datum116.translatedRoot Elkies28.K28Q013.datum117.translatedRoot
    Elkies28.K28Q013.datum115.exponent Elkies28.K28Q013.datum116.exponent Elkies28.K28Q013.datum117.exponent
    Elkies28.K28Q013.datum115.root Elkies28.K28Q013.datum116.root Elkies28.K28Q013.datum117.root
    22732 22733 22734
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum115 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum115 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum115 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22732, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum116 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum116 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum116 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22733, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum117 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum117 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum117 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22734, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137449) =
      [(22732, 2), (22733, 2), (22734, 2)])

/-- Fully split scalar CSR row 137450, above 258613. -/
theorem row_137450 : ordinaryPi (FullData.A.row (137450 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 258613) := ⟨Elkies28.K28Q013.datum118.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137450 : Fin 149155) 258613
    Elkies28.K28Q013.datum118.translatedRoot Elkies28.K28Q013.datum119.translatedRoot Elkies28.K28Q013.datum120.translatedRoot
    Elkies28.K28Q013.datum118.exponent Elkies28.K28Q013.datum119.exponent Elkies28.K28Q013.datum120.exponent
    Elkies28.K28Q013.datum118.root Elkies28.K28Q013.datum119.root Elkies28.K28Q013.datum120.root
    22735 22736 22737
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum118 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum118 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum118 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22735, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum119 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum119 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum119 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22736, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum120 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum120 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum120 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22737, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137450) =
      [(22735, 2), (22736, 2), (22737, 2)])

/-- Fully split scalar CSR row 137451, above 258617. -/
theorem row_137451 : ordinaryPi (FullData.A.row (137451 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 258617) := ⟨Elkies28.K28Q013.datum121.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137451 : Fin 149155) 258617
    Elkies28.K28Q013.datum121.translatedRoot Elkies28.K28Q013.datum122.translatedRoot Elkies28.K28Q013.datum123.translatedRoot
    Elkies28.K28Q013.datum121.exponent Elkies28.K28Q013.datum122.exponent Elkies28.K28Q013.datum123.exponent
    Elkies28.K28Q013.datum121.root Elkies28.K28Q013.datum122.root Elkies28.K28Q013.datum123.root
    22738 22739 22740
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum121 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum121 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum121 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22738, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum122 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum122 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum122 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22739, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum123 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum123 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum123 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22740, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137451) =
      [(22738, 2), (22739, 2), (22740, 2)])

/-- Fully split scalar CSR row 137452, above 258623. -/
theorem row_137452 : ordinaryPi (FullData.A.row (137452 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 258623) := ⟨Elkies28.K28Q013.datum124.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137452 : Fin 149155) 258623
    Elkies28.K28Q013.datum124.translatedRoot Elkies28.K28Q013.datum125.translatedRoot Elkies28.K28Q013.datum126.translatedRoot
    Elkies28.K28Q013.datum124.exponent Elkies28.K28Q013.datum125.exponent Elkies28.K28Q013.datum126.exponent
    Elkies28.K28Q013.datum124.root Elkies28.K28Q013.datum125.root Elkies28.K28Q013.datum126.root
    22741 22742 22743
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum124 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum124 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum124 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22741, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum125 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum125 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum125 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22742, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum126 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum126 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum126 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22743, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137452) =
      [(22741, 2), (22742, 2), (22743, 2)])

/-- Fully split scalar CSR row 137453, above 258637. -/
theorem row_137453 : ordinaryPi (FullData.A.row (137453 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 258637) := ⟨Elkies28.K28Q013.datum128.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137453 : Fin 149155) 258637
    Elkies28.K28Q013.datum128.translatedRoot Elkies28.K28Q013.datum129.translatedRoot Elkies28.K28Q013.datum130.translatedRoot
    Elkies28.K28Q013.datum128.exponent Elkies28.K28Q013.datum129.exponent Elkies28.K28Q013.datum130.exponent
    Elkies28.K28Q013.datum128.root Elkies28.K28Q013.datum129.root Elkies28.K28Q013.datum130.root
    22745 22746 22747
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum128 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum128 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum128 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22745, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum129 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum129 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum129 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22746, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum130 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum130 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum130 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22747, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137453) =
      [(22745, 2), (22746, 2), (22747, 2)])

/-- Fully split scalar CSR row 137454, above 258919. -/
theorem row_137454 : ordinaryPi (FullData.A.row (137454 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 258919) := ⟨Elkies28.K28Q013.datum145.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137454 : Fin 149155) 258919
    Elkies28.K28Q013.datum145.translatedRoot Elkies28.K28Q013.datum146.translatedRoot Elkies28.K28Q013.datum147.translatedRoot
    Elkies28.K28Q013.datum145.exponent Elkies28.K28Q013.datum146.exponent Elkies28.K28Q013.datum147.exponent
    Elkies28.K28Q013.datum145.root Elkies28.K28Q013.datum146.root Elkies28.K28Q013.datum147.root
    22762 22763 22764
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum145 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum145 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum145 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22762, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum146 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum146 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum146 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22763, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum147 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum147 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum147 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22764, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137454) =
      [(22762, 2), (22763, 2), (22764, 2)])

/-- Fully split scalar CSR row 137455, above 258967. -/
theorem row_137455 : ordinaryPi (FullData.A.row (137455 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 258967) := ⟨Elkies28.K28Q013.datum149.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137455 : Fin 149155) 258967
    Elkies28.K28Q013.datum149.translatedRoot Elkies28.K28Q013.datum150.translatedRoot Elkies28.K28Q013.datum151.translatedRoot
    Elkies28.K28Q013.datum149.exponent Elkies28.K28Q013.datum150.exponent Elkies28.K28Q013.datum151.exponent
    Elkies28.K28Q013.datum149.root Elkies28.K28Q013.datum150.root Elkies28.K28Q013.datum151.root
    22766 22767 22768
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum149 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum149 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum149 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22766, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum150 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum150 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum150 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22767, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum151 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum151 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum151 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22768, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137455) =
      [(22766, 2), (22767, 2), (22768, 2)])

/-- Fully split scalar CSR row 137456, above 258971. -/
theorem row_137456 : ordinaryPi (FullData.A.row (137456 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 258971) := ⟨Elkies28.K28Q013.datum152.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137456 : Fin 149155) 258971
    Elkies28.K28Q013.datum152.translatedRoot Elkies28.K28Q013.datum153.translatedRoot Elkies28.K28Q013.datum154.translatedRoot
    Elkies28.K28Q013.datum152.exponent Elkies28.K28Q013.datum153.exponent Elkies28.K28Q013.datum154.exponent
    Elkies28.K28Q013.datum152.root Elkies28.K28Q013.datum153.root Elkies28.K28Q013.datum154.root
    22769 22770 22771
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum152 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum152 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum152 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22769, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum153 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum153 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum153 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22770, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum154 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum154 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum154 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22771, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137456) =
      [(22769, 2), (22770, 2), (22771, 2)])

/-- Fully split scalar CSR row 137457, above 258983. -/
theorem row_137457 : ordinaryPi (FullData.A.row (137457 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 258983) := ⟨Elkies28.K28Q013.datum156.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137457 : Fin 149155) 258983
    Elkies28.K28Q013.datum156.translatedRoot Elkies28.K28Q013.datum157.translatedRoot Elkies28.K28Q013.datum158.translatedRoot
    Elkies28.K28Q013.datum156.exponent Elkies28.K28Q013.datum157.exponent Elkies28.K28Q013.datum158.exponent
    Elkies28.K28Q013.datum156.root Elkies28.K28Q013.datum157.root Elkies28.K28Q013.datum158.root
    22773 22774 22775
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum156 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum156 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum156 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22773, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum157 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum157 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum157 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22774, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum158 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum158 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum158 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22775, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137457) =
      [(22773, 2), (22774, 2), (22775, 2)])

/-- Fully split scalar CSR row 137458, above 259033. -/
theorem row_137458 : ordinaryPi (FullData.A.row (137458 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 259033) := ⟨Elkies28.K28Q013.datum162.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137458 : Fin 149155) 259033
    Elkies28.K28Q013.datum162.translatedRoot Elkies28.K28Q013.datum163.translatedRoot Elkies28.K28Q013.datum164.translatedRoot
    Elkies28.K28Q013.datum162.exponent Elkies28.K28Q013.datum163.exponent Elkies28.K28Q013.datum164.exponent
    Elkies28.K28Q013.datum162.root Elkies28.K28Q013.datum163.root Elkies28.K28Q013.datum164.root
    22779 22780 22781
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum162 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum162 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum162 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22779, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum163 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum163 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum163 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum164 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum164 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum164 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22781, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137458) =
      [(22779, 2), (22780, 2), (22781, 2)])

/-- Fully split scalar CSR row 137459, above 259177. -/
theorem row_137459 : ordinaryPi (FullData.A.row (137459 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 259177) := ⟨Elkies28.K28Q013.datum170.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137459 : Fin 149155) 259177
    Elkies28.K28Q013.datum170.translatedRoot Elkies28.K28Q013.datum171.translatedRoot Elkies28.K28Q013.datum172.translatedRoot
    Elkies28.K28Q013.datum170.exponent Elkies28.K28Q013.datum171.exponent Elkies28.K28Q013.datum172.exponent
    Elkies28.K28Q013.datum170.root Elkies28.K28Q013.datum171.root Elkies28.K28Q013.datum172.root
    22787 22788 22789
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum170 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum170 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum170 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22787, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum171 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum171 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum171 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22788, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum172 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum172 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum172 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22789, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137459) =
      [(22787, 2), (22788, 2), (22789, 2)])

/-- Fully split scalar CSR row 137460, above 259309. -/
theorem row_137460 : ordinaryPi (FullData.A.row (137460 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 259309) := ⟨Elkies28.K28Q013.datum177.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137460 : Fin 149155) 259309
    Elkies28.K28Q013.datum177.translatedRoot Elkies28.K28Q013.datum178.translatedRoot Elkies28.K28Q013.datum179.translatedRoot
    Elkies28.K28Q013.datum177.exponent Elkies28.K28Q013.datum178.exponent Elkies28.K28Q013.datum179.exponent
    Elkies28.K28Q013.datum177.root Elkies28.K28Q013.datum178.root Elkies28.K28Q013.datum179.root
    22794 22795 22796
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum177 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum177 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum177 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22794, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum178 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum178 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum178 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22795, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum179 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum179 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum179 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22796, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137460) =
      [(22794, 2), (22795, 2), (22796, 2)])

/-- Fully split scalar CSR row 137461, above 259379. -/
theorem row_137461 : ordinaryPi (FullData.A.row (137461 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 259379) := ⟨Elkies28.K28Q013.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137461 : Fin 149155) 259379
    Elkies28.K28Q013.datum181.translatedRoot Elkies28.K28Q013.datum182.translatedRoot Elkies28.K28Q013.datum183.translatedRoot
    Elkies28.K28Q013.datum181.exponent Elkies28.K28Q013.datum182.exponent Elkies28.K28Q013.datum183.exponent
    Elkies28.K28Q013.datum181.root Elkies28.K28Q013.datum182.root Elkies28.K28Q013.datum183.root
    22798 22799 22800
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum181 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum181 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum181 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22798, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum182 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum182 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum182 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22799, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum183 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum183 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum183 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22800, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137461) =
      [(22798, 2), (22799, 2), (22800, 2)])

/-- Fully split scalar CSR row 137462, above 259537. -/
theorem row_137462 : ordinaryPi (FullData.A.row (137462 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 259537) := ⟨Elkies28.K28Q013.datum193.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137462 : Fin 149155) 259537
    Elkies28.K28Q013.datum193.translatedRoot Elkies28.K28Q013.datum194.translatedRoot Elkies28.K28Q013.datum195.translatedRoot
    Elkies28.K28Q013.datum193.exponent Elkies28.K28Q013.datum194.exponent Elkies28.K28Q013.datum195.exponent
    Elkies28.K28Q013.datum193.root Elkies28.K28Q013.datum194.root Elkies28.K28Q013.datum195.root
    22810 22811 22812
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum193 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum193 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum193 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22810, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum194 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum194 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum194 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22811, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum195 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum195 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum195 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22812, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137462) =
      [(22810, 2), (22811, 2), (22812, 2)])

/-- Fully split scalar CSR row 137463, above 259619. -/
theorem row_137463 : ordinaryPi (FullData.A.row (137463 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 259619) := ⟨Elkies28.K28Q013.datum198.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137463 : Fin 149155) 259619
    Elkies28.K28Q013.datum198.translatedRoot Elkies28.K28Q013.datum199.translatedRoot Elkies28.K28Q013.datum200.translatedRoot
    Elkies28.K28Q013.datum198.exponent Elkies28.K28Q013.datum199.exponent Elkies28.K28Q013.datum200.exponent
    Elkies28.K28Q013.datum198.root Elkies28.K28Q013.datum199.root Elkies28.K28Q013.datum200.root
    22815 22816 22817
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum198 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum198 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum198 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22815, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum199 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum199 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum199 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22816, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum200 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum200 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum200 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22817, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137463) =
      [(22815, 2), (22816, 2), (22817, 2)])

/-- Fully split scalar CSR row 137464, above 259627. -/
theorem row_137464 : ordinaryPi (FullData.A.row (137464 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 259627) := ⟨Elkies28.K28Q013.datum202.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137464 : Fin 149155) 259627
    Elkies28.K28Q013.datum202.translatedRoot Elkies28.K28Q013.datum203.translatedRoot Elkies28.K28Q013.datum204.translatedRoot
    Elkies28.K28Q013.datum202.exponent Elkies28.K28Q013.datum203.exponent Elkies28.K28Q013.datum204.exponent
    Elkies28.K28Q013.datum202.root Elkies28.K28Q013.datum203.root Elkies28.K28Q013.datum204.root
    22819 22820 22821
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum202 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum202 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum202 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22819, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum203 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum203 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum203 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22820, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum204 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum204 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum204 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22821, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137464) =
      [(22819, 2), (22820, 2), (22821, 2)])

/-- Fully split scalar CSR row 137465, above 259639. -/
theorem row_137465 : ordinaryPi (FullData.A.row (137465 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 259639) := ⟨Elkies28.K28Q013.datum206.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137465 : Fin 149155) 259639
    Elkies28.K28Q013.datum206.translatedRoot Elkies28.K28Q013.datum207.translatedRoot Elkies28.K28Q013.datum208.translatedRoot
    Elkies28.K28Q013.datum206.exponent Elkies28.K28Q013.datum207.exponent Elkies28.K28Q013.datum208.exponent
    Elkies28.K28Q013.datum206.root Elkies28.K28Q013.datum207.root Elkies28.K28Q013.datum208.root
    22823 22824 22825
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum206 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum206 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum206 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22823, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum207 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum207 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum207 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22824, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum208 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum208 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum208 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22825, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137465) =
      [(22823, 2), (22824, 2), (22825, 2)])

/-- Fully split scalar CSR row 137466, above 259643. -/
theorem row_137466 : ordinaryPi (FullData.A.row (137466 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 259643) := ⟨Elkies28.K28Q013.datum209.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137466 : Fin 149155) 259643
    Elkies28.K28Q013.datum209.translatedRoot Elkies28.K28Q013.datum210.translatedRoot Elkies28.K28Q013.datum211.translatedRoot
    Elkies28.K28Q013.datum209.exponent Elkies28.K28Q013.datum210.exponent Elkies28.K28Q013.datum211.exponent
    Elkies28.K28Q013.datum209.root Elkies28.K28Q013.datum210.root Elkies28.K28Q013.datum211.root
    22826 22827 22828
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum209 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum209 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum209 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22826, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum210 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum210 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum210 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22827, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum211 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum211 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum211 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22828, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137466) =
      [(22826, 2), (22827, 2), (22828, 2)])

/-- Fully split scalar CSR row 137467, above 259801. -/
theorem row_137467 : ordinaryPi (FullData.A.row (137467 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 259801) := ⟨Elkies28.K28Q013.datum219.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137467 : Fin 149155) 259801
    Elkies28.K28Q013.datum219.translatedRoot Elkies28.K28Q013.datum220.translatedRoot Elkies28.K28Q013.datum221.translatedRoot
    Elkies28.K28Q013.datum219.exponent Elkies28.K28Q013.datum220.exponent Elkies28.K28Q013.datum221.exponent
    Elkies28.K28Q013.datum219.root Elkies28.K28Q013.datum220.root Elkies28.K28Q013.datum221.root
    22836 22837 22838
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum219 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum219 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum219 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22836, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum220 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum220 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum220 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22837, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum221 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum221 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum221 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22838, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137467) =
      [(22836, 2), (22837, 2), (22838, 2)])

/-- Fully split scalar CSR row 137468, above 259823. -/
theorem row_137468 : ordinaryPi (FullData.A.row (137468 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 259823) := ⟨Elkies28.K28Q013.datum223.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137468 : Fin 149155) 259823
    Elkies28.K28Q013.datum223.translatedRoot Elkies28.K28Q013.datum224.translatedRoot Elkies28.K28Q013.datum225.translatedRoot
    Elkies28.K28Q013.datum223.exponent Elkies28.K28Q013.datum224.exponent Elkies28.K28Q013.datum225.exponent
    Elkies28.K28Q013.datum223.root Elkies28.K28Q013.datum224.root Elkies28.K28Q013.datum225.root
    22840 22841 22842
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum223 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum223 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum223 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22840, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum224 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum224 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum224 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22841, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum225 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum225 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum225 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22842, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137468) =
      [(22840, 2), (22841, 2), (22842, 2)])

/-- Fully split scalar CSR row 137469, above 259907. -/
theorem row_137469 : ordinaryPi (FullData.A.row (137469 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 259907) := ⟨Elkies28.K28Q013.datum230.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137469 : Fin 149155) 259907
    Elkies28.K28Q013.datum230.translatedRoot Elkies28.K28Q013.datum231.translatedRoot Elkies28.K28Q013.datum232.translatedRoot
    Elkies28.K28Q013.datum230.exponent Elkies28.K28Q013.datum231.exponent Elkies28.K28Q013.datum232.exponent
    Elkies28.K28Q013.datum230.root Elkies28.K28Q013.datum231.root Elkies28.K28Q013.datum232.root
    22847 22848 22849
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum230 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum230 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum230 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22847, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum231 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum231 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum231 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22848, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum232 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum232 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum232 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22849, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137469) =
      [(22847, 2), (22848, 2), (22849, 2)])

/-- Fully split scalar CSR row 137470, above 259933. -/
theorem row_137470 : ordinaryPi (FullData.A.row (137470 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 259933) := ⟨Elkies28.K28Q013.datum233.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137470 : Fin 149155) 259933
    Elkies28.K28Q013.datum233.translatedRoot Elkies28.K28Q013.datum234.translatedRoot Elkies28.K28Q013.datum235.translatedRoot
    Elkies28.K28Q013.datum233.exponent Elkies28.K28Q013.datum234.exponent Elkies28.K28Q013.datum235.exponent
    Elkies28.K28Q013.datum233.root Elkies28.K28Q013.datum234.root Elkies28.K28Q013.datum235.root
    22850 22851 22852
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum233 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum233 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum233 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22850, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum234 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum234 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum234 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22851, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum235 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum235 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum235 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22852, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137470) =
      [(22850, 2), (22851, 2), (22852, 2)])

/-- Fully split scalar CSR row 137471, above 259937. -/
theorem row_137471 : ordinaryPi (FullData.A.row (137471 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 259937) := ⟨Elkies28.K28Q013.datum236.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137471 : Fin 149155) 259937
    Elkies28.K28Q013.datum236.translatedRoot Elkies28.K28Q013.datum237.translatedRoot Elkies28.K28Q013.datum238.translatedRoot
    Elkies28.K28Q013.datum236.exponent Elkies28.K28Q013.datum237.exponent Elkies28.K28Q013.datum238.exponent
    Elkies28.K28Q013.datum236.root Elkies28.K28Q013.datum237.root Elkies28.K28Q013.datum238.root
    22853 22854 22855
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum236 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum236 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum236 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22853, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum237 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum237 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum237 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22854, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum238 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum238 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum238 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22855, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137471) =
      [(22853, 2), (22854, 2), (22855, 2)])

/-- Fully split scalar CSR row 137472, above 259949. -/
theorem row_137472 : ordinaryPi (FullData.A.row (137472 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 259949) := ⟨Elkies28.K28Q013.datum240.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137472 : Fin 149155) 259949
    Elkies28.K28Q013.datum240.translatedRoot Elkies28.K28Q013.datum241.translatedRoot Elkies28.K28Q013.datum242.translatedRoot
    Elkies28.K28Q013.datum240.exponent Elkies28.K28Q013.datum241.exponent Elkies28.K28Q013.datum242.exponent
    Elkies28.K28Q013.datum240.root Elkies28.K28Q013.datum241.root Elkies28.K28Q013.datum242.root
    22857 22858 22859
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum240 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum240 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum240 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22857, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum241 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum241 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum241 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum242 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum242 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum242 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22859, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137472) =
      [(22857, 2), (22858, 2), (22859, 2)])

/-- Fully split scalar CSR row 137473, above 260003. -/
theorem row_137473 : ordinaryPi (FullData.A.row (137473 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 260003) := ⟨Elkies28.K28Q013.datum246.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137473 : Fin 149155) 260003
    Elkies28.K28Q013.datum246.translatedRoot Elkies28.K28Q013.datum247.translatedRoot Elkies28.K28Q013.datum248.translatedRoot
    Elkies28.K28Q013.datum246.exponent Elkies28.K28Q013.datum247.exponent Elkies28.K28Q013.datum248.exponent
    Elkies28.K28Q013.datum246.root Elkies28.K28Q013.datum247.root Elkies28.K28Q013.datum248.root
    22863 22864 22865
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum246 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum246 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum246 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22863, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum247 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum247 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum247 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22864, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum248 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum248 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum248 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22865, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137473) =
      [(22863, 2), (22864, 2), (22865, 2)])

/-- Fully split scalar CSR row 137474, above 260089. -/
theorem row_137474 : ordinaryPi (FullData.A.row (137474 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 260089) := ⟨Elkies28.K28Q013.datum251.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137474 : Fin 149155) 260089
    Elkies28.K28Q013.datum251.translatedRoot Elkies28.K28Q013.datum252.translatedRoot Elkies28.K28Q013.datum253.translatedRoot
    Elkies28.K28Q013.datum251.exponent Elkies28.K28Q013.datum252.exponent Elkies28.K28Q013.datum253.exponent
    Elkies28.K28Q013.datum251.root Elkies28.K28Q013.datum252.root Elkies28.K28Q013.datum253.root
    22868 22869 22870
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum251 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum251 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum251 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22868, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum252 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum252 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum252 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22869, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum253 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum253 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum253 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22870, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137474) =
      [(22868, 2), (22869, 2), (22870, 2)])

/-- Fully split scalar CSR row 137475, above 260207. -/
theorem row_137475 : ordinaryPi (FullData.A.row (137475 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 260207) := ⟨Elkies28.K28Q013.datum260.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137475 : Fin 149155) 260207
    Elkies28.K28Q013.datum260.translatedRoot Elkies28.K28Q013.datum261.translatedRoot Elkies28.K28Q013.datum262.translatedRoot
    Elkies28.K28Q013.datum260.exponent Elkies28.K28Q013.datum261.exponent Elkies28.K28Q013.datum262.exponent
    Elkies28.K28Q013.datum260.root Elkies28.K28Q013.datum261.root Elkies28.K28Q013.datum262.root
    22877 22878 22879
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum260 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum260 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum260 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22877, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum261 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum261 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum261 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22878, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum262 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum262 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum262 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22879, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137475) =
      [(22877, 2), (22878, 2), (22879, 2)])

/-- Fully split scalar CSR row 137476, above 260213. -/
theorem row_137476 : ordinaryPi (FullData.A.row (137476 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 260213) := ⟨Elkies28.K28Q013.datum263.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137476 : Fin 149155) 260213
    Elkies28.K28Q013.datum263.translatedRoot Elkies28.K28Q013.datum264.translatedRoot Elkies28.K28Q013.datum265.translatedRoot
    Elkies28.K28Q013.datum263.exponent Elkies28.K28Q013.datum264.exponent Elkies28.K28Q013.datum265.exponent
    Elkies28.K28Q013.datum263.root Elkies28.K28Q013.datum264.root Elkies28.K28Q013.datum265.root
    22880 22881 22882
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum263 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum263 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum263 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22880, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum264 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum264 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum264 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22881, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum265 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum265 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum265 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22882, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137476) =
      [(22880, 2), (22881, 2), (22882, 2)])

/-- Fully split scalar CSR row 137477, above 260411. -/
theorem row_137477 : ordinaryPi (FullData.A.row (137477 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 260411) := ⟨Elkies28.K28Q013.datum272.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137477 : Fin 149155) 260411
    Elkies28.K28Q013.datum272.translatedRoot Elkies28.K28Q013.datum273.translatedRoot Elkies28.K28Q013.datum274.translatedRoot
    Elkies28.K28Q013.datum272.exponent Elkies28.K28Q013.datum273.exponent Elkies28.K28Q013.datum274.exponent
    Elkies28.K28Q013.datum272.root Elkies28.K28Q013.datum273.root Elkies28.K28Q013.datum274.root
    22889 22890 22891
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum272 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum272 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum272 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22889, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum273 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum273 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum273 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22890, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum274 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum274 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum274 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22891, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137477) =
      [(22889, 2), (22890, 2), (22891, 2)])

/-- Fully split scalar CSR row 137478, above 260419. -/
theorem row_137478 : ordinaryPi (FullData.A.row (137478 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 260419) := ⟨Elkies28.K28Q013.datum275.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137478 : Fin 149155) 260419
    Elkies28.K28Q013.datum275.translatedRoot Elkies28.K28Q013.datum276.translatedRoot Elkies28.K28Q013.datum277.translatedRoot
    Elkies28.K28Q013.datum275.exponent Elkies28.K28Q013.datum276.exponent Elkies28.K28Q013.datum277.exponent
    Elkies28.K28Q013.datum275.root Elkies28.K28Q013.datum276.root Elkies28.K28Q013.datum277.root
    22892 22893 22894
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum275 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum275 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum275 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22892, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum276 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum276 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum276 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22893, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum277 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum277 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum277 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22894, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137478) =
      [(22892, 2), (22893, 2), (22894, 2)])

/-- Fully split scalar CSR row 137479, above 260483. -/
theorem row_137479 : ordinaryPi (FullData.A.row (137479 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 260483) := ⟨Elkies28.K28Q013.datum279.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137479 : Fin 149155) 260483
    Elkies28.K28Q013.datum279.translatedRoot Elkies28.K28Q013.datum280.translatedRoot Elkies28.K28Q013.datum281.translatedRoot
    Elkies28.K28Q013.datum279.exponent Elkies28.K28Q013.datum280.exponent Elkies28.K28Q013.datum281.exponent
    Elkies28.K28Q013.datum279.root Elkies28.K28Q013.datum280.root Elkies28.K28Q013.datum281.root
    22896 22897 22898
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum279 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum279 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum279 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22896, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum280 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum280 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum280 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22897, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum281 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum281 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum281 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22898, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137479) =
      [(22896, 2), (22897, 2), (22898, 2)])

/-- Fully split scalar CSR row 137480, above 260549. -/
theorem row_137480 : ordinaryPi (FullData.A.row (137480 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 260549) := ⟨Elkies28.K28Q013.datum284.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137480 : Fin 149155) 260549
    Elkies28.K28Q013.datum284.translatedRoot Elkies28.K28Q013.datum285.translatedRoot Elkies28.K28Q013.datum286.translatedRoot
    Elkies28.K28Q013.datum284.exponent Elkies28.K28Q013.datum285.exponent Elkies28.K28Q013.datum286.exponent
    Elkies28.K28Q013.datum284.root Elkies28.K28Q013.datum285.root Elkies28.K28Q013.datum286.root
    22901 22902 22903
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum284 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum284 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum284 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22901, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum285 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum285 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum285 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22902, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum286 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum286 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum286 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22903, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137480) =
      [(22901, 2), (22902, 2), (22903, 2)])

/-- Fully split scalar CSR row 137481, above 260551. -/
theorem row_137481 : ordinaryPi (FullData.A.row (137481 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 260551) := ⟨Elkies28.K28Q013.datum287.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137481 : Fin 149155) 260551
    Elkies28.K28Q013.datum287.translatedRoot Elkies28.K28Q013.datum288.translatedRoot Elkies28.K28Q013.datum289.translatedRoot
    Elkies28.K28Q013.datum287.exponent Elkies28.K28Q013.datum288.exponent Elkies28.K28Q013.datum289.exponent
    Elkies28.K28Q013.datum287.root Elkies28.K28Q013.datum288.root Elkies28.K28Q013.datum289.root
    22904 22905 22906
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum287 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum287 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum287 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22904, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum288 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum288 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum288 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22905, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum289 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum289 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum289 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22906, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137481) =
      [(22904, 2), (22905, 2), (22906, 2)])

/-- Fully split scalar CSR row 137482, above 260609. -/
theorem row_137482 : ordinaryPi (FullData.A.row (137482 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 260609) := ⟨Elkies28.K28Q013.datum293.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137482 : Fin 149155) 260609
    Elkies28.K28Q013.datum293.translatedRoot Elkies28.K28Q013.datum294.translatedRoot Elkies28.K28Q013.datum295.translatedRoot
    Elkies28.K28Q013.datum293.exponent Elkies28.K28Q013.datum294.exponent Elkies28.K28Q013.datum295.exponent
    Elkies28.K28Q013.datum293.root Elkies28.K28Q013.datum294.root Elkies28.K28Q013.datum295.root
    22910 22911 22912
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum293 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum293 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum293 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22910, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum294 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum294 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum294 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22911, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum295 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum295 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum295 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22912, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137482) =
      [(22910, 2), (22911, 2), (22912, 2)])

/-- Fully split scalar CSR row 137483, above 260713. -/
theorem row_137483 : ordinaryPi (FullData.A.row (137483 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 260713) := ⟨Elkies28.K28Q013.datum300.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137483 : Fin 149155) 260713
    Elkies28.K28Q013.datum300.translatedRoot Elkies28.K28Q013.datum301.translatedRoot Elkies28.K28Q013.datum302.translatedRoot
    Elkies28.K28Q013.datum300.exponent Elkies28.K28Q013.datum301.exponent Elkies28.K28Q013.datum302.exponent
    Elkies28.K28Q013.datum300.root Elkies28.K28Q013.datum301.root Elkies28.K28Q013.datum302.root
    22917 22918 22919
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum300 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum300 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum300 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22917, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum301 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum301 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum301 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22918, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum302 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum302 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum302 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22919, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137483) =
      [(22917, 2), (22918, 2), (22919, 2)])

/-- Fully split scalar CSR row 137484, above 260747. -/
theorem row_137484 : ordinaryPi (FullData.A.row (137484 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 260747) := ⟨Elkies28.K28Q013.datum304.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137484 : Fin 149155) 260747
    Elkies28.K28Q013.datum304.translatedRoot Elkies28.K28Q013.datum305.translatedRoot Elkies28.K28Q013.datum306.translatedRoot
    Elkies28.K28Q013.datum304.exponent Elkies28.K28Q013.datum305.exponent Elkies28.K28Q013.datum306.exponent
    Elkies28.K28Q013.datum304.root Elkies28.K28Q013.datum305.root Elkies28.K28Q013.datum306.root
    22921 22922 22923
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum304 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum304 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum304 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22921, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum305 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum305 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum305 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22922, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum306 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum306 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum306 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22923, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137484) =
      [(22921, 2), (22922, 2), (22923, 2)])

/-- Fully split scalar CSR row 137485, above 260809. -/
theorem row_137485 : ordinaryPi (FullData.A.row (137485 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 260809) := ⟨Elkies28.K28Q013.datum310.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137485 : Fin 149155) 260809
    Elkies28.K28Q013.datum310.translatedRoot Elkies28.K28Q013.datum311.translatedRoot Elkies28.K28Q013.datum312.translatedRoot
    Elkies28.K28Q013.datum310.exponent Elkies28.K28Q013.datum311.exponent Elkies28.K28Q013.datum312.exponent
    Elkies28.K28Q013.datum310.root Elkies28.K28Q013.datum311.root Elkies28.K28Q013.datum312.root
    22927 22928 22929
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum310 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum310 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum310 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22927, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum311 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum311 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum311 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22928, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum312 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum312 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum312 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22929, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137485) =
      [(22927, 2), (22928, 2), (22929, 2)])

/-- Fully split scalar CSR row 137486, above 261059. -/
theorem row_137486 : ordinaryPi (FullData.A.row (137486 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 261059) := ⟨Elkies28.K28Q013.datum326.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137486 : Fin 149155) 261059
    Elkies28.K28Q013.datum326.translatedRoot Elkies28.K28Q013.datum327.translatedRoot Elkies28.K28Q013.datum328.translatedRoot
    Elkies28.K28Q013.datum326.exponent Elkies28.K28Q013.datum327.exponent Elkies28.K28Q013.datum328.exponent
    Elkies28.K28Q013.datum326.root Elkies28.K28Q013.datum327.root Elkies28.K28Q013.datum328.root
    22943 22944 22945
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum326 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum326 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum326 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22943, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum327 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum327 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum327 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22944, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum328 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum328 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum328 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22945, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137486) =
      [(22943, 2), (22944, 2), (22945, 2)])

/-- Fully split scalar CSR row 137487, above 261251. -/
theorem row_137487 : ordinaryPi (FullData.A.row (137487 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 261251) := ⟨Elkies28.K28Q013.datum334.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137487 : Fin 149155) 261251
    Elkies28.K28Q013.datum334.translatedRoot Elkies28.K28Q013.datum335.translatedRoot Elkies28.K28Q013.datum336.translatedRoot
    Elkies28.K28Q013.datum334.exponent Elkies28.K28Q013.datum335.exponent Elkies28.K28Q013.datum336.exponent
    Elkies28.K28Q013.datum334.root Elkies28.K28Q013.datum335.root Elkies28.K28Q013.datum336.root
    22951 22952 22953
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum334 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum334 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum334 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22951, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum335 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum335 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum335 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22952, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum336 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum336 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum336 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22953, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137487) =
      [(22951, 2), (22952, 2), (22953, 2)])

/-- Fully split scalar CSR row 137488, above 261347. -/
theorem row_137488 : ordinaryPi (FullData.A.row (137488 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 261347) := ⟨Elkies28.K28Q013.datum340.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137488 : Fin 149155) 261347
    Elkies28.K28Q013.datum340.translatedRoot Elkies28.K28Q013.datum341.translatedRoot Elkies28.K28Q013.datum342.translatedRoot
    Elkies28.K28Q013.datum340.exponent Elkies28.K28Q013.datum341.exponent Elkies28.K28Q013.datum342.exponent
    Elkies28.K28Q013.datum340.root Elkies28.K28Q013.datum341.root Elkies28.K28Q013.datum342.root
    22957 22958 22959
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum340 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum340 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum340 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22957, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum341 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum341 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum341 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22958, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum342 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum342 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum342 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22959, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137488) =
      [(22957, 2), (22958, 2), (22959, 2)])

/-- Fully split scalar CSR row 137489, above 261593. -/
theorem row_137489 : ordinaryPi (FullData.A.row (137489 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 261593) := ⟨Elkies28.K28Q013.datum354.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137489 : Fin 149155) 261593
    Elkies28.K28Q013.datum354.translatedRoot Elkies28.K28Q013.datum355.translatedRoot Elkies28.K28Q013.datum356.translatedRoot
    Elkies28.K28Q013.datum354.exponent Elkies28.K28Q013.datum355.exponent Elkies28.K28Q013.datum356.exponent
    Elkies28.K28Q013.datum354.root Elkies28.K28Q013.datum355.root Elkies28.K28Q013.datum356.root
    22971 22972 22973
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum354 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum354 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum354 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22971, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum355 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum355 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum355 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22972, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum356 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum356 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum356 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22973, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137489) =
      [(22971, 2), (22972, 2), (22973, 2)])

/-- Fully split scalar CSR row 137490, above 261637. -/
theorem row_137490 : ordinaryPi (FullData.A.row (137490 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 261637) := ⟨Elkies28.K28Q013.datum359.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137490 : Fin 149155) 261637
    Elkies28.K28Q013.datum359.translatedRoot Elkies28.K28Q013.datum360.translatedRoot Elkies28.K28Q013.datum361.translatedRoot
    Elkies28.K28Q013.datum359.exponent Elkies28.K28Q013.datum360.exponent Elkies28.K28Q013.datum361.exponent
    Elkies28.K28Q013.datum359.root Elkies28.K28Q013.datum360.root Elkies28.K28Q013.datum361.root
    22976 22977 22978
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum359 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum359 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum359 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22976, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum360 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum360 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum360 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22977, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum361 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum361 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum361 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22978, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137490) =
      [(22976, 2), (22977, 2), (22978, 2)])

/-- Fully split scalar CSR row 137491, above 261739. -/
theorem row_137491 : ordinaryPi (FullData.A.row (137491 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 261739) := ⟨Elkies28.K28Q013.datum366.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137491 : Fin 149155) 261739
    Elkies28.K28Q013.datum366.translatedRoot Elkies28.K28Q013.datum367.translatedRoot Elkies28.K28Q013.datum368.translatedRoot
    Elkies28.K28Q013.datum366.exponent Elkies28.K28Q013.datum367.exponent Elkies28.K28Q013.datum368.exponent
    Elkies28.K28Q013.datum366.root Elkies28.K28Q013.datum367.root Elkies28.K28Q013.datum368.root
    22983 22984 22985
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum366 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum366 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum366 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22983, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum367 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum367 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum367 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22984, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum368 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum368 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum368 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22985, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137491) =
      [(22983, 2), (22984, 2), (22985, 2)])

/-- Fully split scalar CSR row 137492, above 261773. -/
theorem row_137492 : ordinaryPi (FullData.A.row (137492 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 261773) := ⟨Elkies28.K28Q013.datum370.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137492 : Fin 149155) 261773
    Elkies28.K28Q013.datum370.translatedRoot Elkies28.K28Q013.datum371.translatedRoot Elkies28.K28Q013.datum372.translatedRoot
    Elkies28.K28Q013.datum370.exponent Elkies28.K28Q013.datum371.exponent Elkies28.K28Q013.datum372.exponent
    Elkies28.K28Q013.datum370.root Elkies28.K28Q013.datum371.root Elkies28.K28Q013.datum372.root
    22987 22988 22989
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum370 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum370 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum370 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22987, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum371 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum371 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum371 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum372 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum372 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum372 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22989, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137492) =
      [(22987, 2), (22988, 2), (22989, 2)])

/-- Fully split scalar CSR row 137493, above 261799. -/
theorem row_137493 : ordinaryPi (FullData.A.row (137493 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 261799) := ⟨Elkies28.K28Q013.datum374.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137493 : Fin 149155) 261799
    Elkies28.K28Q013.datum374.translatedRoot Elkies28.K28Q013.datum375.translatedRoot Elkies28.K28Q013.datum376.translatedRoot
    Elkies28.K28Q013.datum374.exponent Elkies28.K28Q013.datum375.exponent Elkies28.K28Q013.datum376.exponent
    Elkies28.K28Q013.datum374.root Elkies28.K28Q013.datum375.root Elkies28.K28Q013.datum376.root
    22991 22992 22993
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum374 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum374 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum374 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22991, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum375 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum375 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum375 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22992, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum376 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum376 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum376 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22993, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137493) =
      [(22991, 2), (22992, 2), (22993, 2)])

/-- Fully split scalar CSR row 137494, above 261823. -/
theorem row_137494 : ordinaryPi (FullData.A.row (137494 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 261823) := ⟨Elkies28.K28Q013.datum377.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137494 : Fin 149155) 261823
    Elkies28.K28Q013.datum377.translatedRoot Elkies28.K28Q013.datum378.translatedRoot Elkies28.K28Q013.datum379.translatedRoot
    Elkies28.K28Q013.datum377.exponent Elkies28.K28Q013.datum378.exponent Elkies28.K28Q013.datum379.exponent
    Elkies28.K28Q013.datum377.root Elkies28.K28Q013.datum378.root Elkies28.K28Q013.datum379.root
    22994 22995 22996
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum377 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum377 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum377 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22994, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum378 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum378 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum378 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22995, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum379 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum379 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum379 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22996, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137494) =
      [(22994, 2), (22995, 2), (22996, 2)])

/-- Fully split scalar CSR row 137495, above 261847. -/
theorem row_137495 : ordinaryPi (FullData.A.row (137495 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 261847) := ⟨Elkies28.K28Q013.datum380.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137495 : Fin 149155) 261847
    Elkies28.K28Q013.datum380.translatedRoot Elkies28.K28Q013.datum381.translatedRoot Elkies28.K28Q013.datum382.translatedRoot
    Elkies28.K28Q013.datum380.exponent Elkies28.K28Q013.datum381.exponent Elkies28.K28Q013.datum382.exponent
    Elkies28.K28Q013.datum380.root Elkies28.K28Q013.datum381.root Elkies28.K28Q013.datum382.root
    22997 22998 22999
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum380 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum380 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum380 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22997, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum381 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum381 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum381 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22998, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum382 ∈ Elkies28.K28C114.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum382 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum382 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22999, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137495) =
      [(22997, 2), (22998, 2), (22999, 2)])

/-- Fully split scalar CSR row 137496, above 261881. -/
theorem row_137496 : ordinaryPi (FullData.A.row (137496 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 261881) := ⟨Elkies28.K28Q013.datum383.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137496 : Fin 149155) 261881
    Elkies28.K28Q013.datum383.translatedRoot Elkies28.K28Q013.datum384.translatedRoot Elkies28.K28Q013.datum385.translatedRoot
    Elkies28.K28Q013.datum383.exponent Elkies28.K28Q013.datum384.exponent Elkies28.K28Q013.datum385.exponent
    Elkies28.K28Q013.datum383.root Elkies28.K28Q013.datum384.root Elkies28.K28Q013.datum385.root
    23000 23001 23002
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum383 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum383 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum383 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23000, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum384 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum384 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum384 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23001, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum385 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum385 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum385 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23002, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137496) =
      [(23000, 2), (23001, 2), (23002, 2)])

/-- Fully split scalar CSR row 137497, above 261959. -/
theorem row_137497 : ordinaryPi (FullData.A.row (137497 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 261959) := ⟨Elkies28.K28Q013.datum386.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137497 : Fin 149155) 261959
    Elkies28.K28Q013.datum386.translatedRoot Elkies28.K28Q013.datum387.translatedRoot Elkies28.K28Q013.datum388.translatedRoot
    Elkies28.K28Q013.datum386.exponent Elkies28.K28Q013.datum387.exponent Elkies28.K28Q013.datum388.exponent
    Elkies28.K28Q013.datum386.root Elkies28.K28Q013.datum387.root Elkies28.K28Q013.datum388.root
    23003 23004 23005
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum386 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum386 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum386 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23003, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum387 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum387 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum387 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23004, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum388 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum388 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum388 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23005, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137497) =
      [(23003, 2), (23004, 2), (23005, 2)])

/-- Fully split scalar CSR row 137498, above 261977. -/
theorem row_137498 : ordinaryPi (FullData.A.row (137498 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 261977) := ⟨Elkies28.K28Q013.datum390.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137498 : Fin 149155) 261977
    Elkies28.K28Q013.datum390.translatedRoot Elkies28.K28Q013.datum391.translatedRoot Elkies28.K28Q013.datum392.translatedRoot
    Elkies28.K28Q013.datum390.exponent Elkies28.K28Q013.datum391.exponent Elkies28.K28Q013.datum392.exponent
    Elkies28.K28Q013.datum390.root Elkies28.K28Q013.datum391.root Elkies28.K28Q013.datum392.root
    23007 23008 23009
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum390 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum390 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum390 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23007, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum391 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum391 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum391 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23008, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum392 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum392 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum392 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23009, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137498) =
      [(23007, 2), (23008, 2), (23009, 2)])

/-- Fully split scalar CSR row 137499, above 262049. -/
theorem row_137499 : ordinaryPi (FullData.A.row (137499 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 262049) := ⟨Elkies28.K28Q013.datum395.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137499 : Fin 149155) 262049
    Elkies28.K28Q013.datum395.translatedRoot Elkies28.K28Q013.datum396.translatedRoot Elkies28.K28Q013.datum397.translatedRoot
    Elkies28.K28Q013.datum395.exponent Elkies28.K28Q013.datum396.exponent Elkies28.K28Q013.datum397.exponent
    Elkies28.K28Q013.datum395.root Elkies28.K28Q013.datum396.root Elkies28.K28Q013.datum397.root
    23012 23013 23014
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum395 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum395 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum395 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23012, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum396 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum396 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum396 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23013, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum397 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum397 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum397 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23014, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137499) =
      [(23012, 2), (23013, 2), (23014, 2)])

/-- Fully split scalar CSR row 137500, above 262069. -/
theorem row_137500 : ordinaryPi (FullData.A.row (137500 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 262069) := ⟨Elkies28.K28Q013.datum399.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137500 : Fin 149155) 262069
    Elkies28.K28Q013.datum399.translatedRoot Elkies28.K28Q014.datum000.translatedRoot Elkies28.K28Q014.datum001.translatedRoot
    Elkies28.K28Q013.datum399.exponent Elkies28.K28Q014.datum000.exponent Elkies28.K28Q014.datum001.exponent
    Elkies28.K28Q013.datum399.root Elkies28.K28Q014.datum000.root Elkies28.K28Q014.datum001.root
    23016 23017 23018
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum399 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum399 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum399 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23016, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum000 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum000 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum000 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23017, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum001 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum001 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum001 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23018, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137500) =
      [(23016, 2), (23017, 2), (23018, 2)])

/-- Fully split scalar CSR row 137501, above 262153. -/
theorem row_137501 : ordinaryPi (FullData.A.row (137501 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 262153) := ⟨Elkies28.K28Q014.datum008.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137501 : Fin 149155) 262153
    Elkies28.K28Q014.datum008.translatedRoot Elkies28.K28Q014.datum009.translatedRoot Elkies28.K28Q014.datum010.translatedRoot
    Elkies28.K28Q014.datum008.exponent Elkies28.K28Q014.datum009.exponent Elkies28.K28Q014.datum010.exponent
    Elkies28.K28Q014.datum008.root Elkies28.K28Q014.datum009.root Elkies28.K28Q014.datum010.root
    23025 23026 23027
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum008 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum008 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum008 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23025, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum009 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum009 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum009 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23026, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum010 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum010 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum010 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23027, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137501) =
      [(23025, 2), (23026, 2), (23027, 2)])

/-- Fully split scalar CSR row 137502, above 262187. -/
theorem row_137502 : ordinaryPi (FullData.A.row (137502 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 262187) := ⟨Elkies28.K28Q014.datum011.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137502 : Fin 149155) 262187
    Elkies28.K28Q014.datum011.translatedRoot Elkies28.K28Q014.datum012.translatedRoot Elkies28.K28Q014.datum013.translatedRoot
    Elkies28.K28Q014.datum011.exponent Elkies28.K28Q014.datum012.exponent Elkies28.K28Q014.datum013.exponent
    Elkies28.K28Q014.datum011.root Elkies28.K28Q014.datum012.root Elkies28.K28Q014.datum013.root
    23028 23029 23030
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum011 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum011 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum011 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23028, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum012 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum012 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum012 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23029, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum013 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum013 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum013 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23030, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137502) =
      [(23028, 2), (23029, 2), (23030, 2)])

/-- Fully split scalar CSR row 137503, above 262193. -/
theorem row_137503 : ordinaryPi (FullData.A.row (137503 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 262193) := ⟨Elkies28.K28Q014.datum014.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137503 : Fin 149155) 262193
    Elkies28.K28Q014.datum014.translatedRoot Elkies28.K28Q014.datum015.translatedRoot Elkies28.K28Q014.datum016.translatedRoot
    Elkies28.K28Q014.datum014.exponent Elkies28.K28Q014.datum015.exponent Elkies28.K28Q014.datum016.exponent
    Elkies28.K28Q014.datum014.root Elkies28.K28Q014.datum015.root Elkies28.K28Q014.datum016.root
    23031 23032 23033
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum014 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum014 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum014 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23031, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum015 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum015 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum015 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23032, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum016 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum016 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum016 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23033, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137503) =
      [(23031, 2), (23032, 2), (23033, 2)])

/-- Fully split scalar CSR row 137504, above 262217. -/
theorem row_137504 : ordinaryPi (FullData.A.row (137504 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 262217) := ⟨Elkies28.K28Q014.datum017.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137504 : Fin 149155) 262217
    Elkies28.K28Q014.datum017.translatedRoot Elkies28.K28Q014.datum018.translatedRoot Elkies28.K28Q014.datum019.translatedRoot
    Elkies28.K28Q014.datum017.exponent Elkies28.K28Q014.datum018.exponent Elkies28.K28Q014.datum019.exponent
    Elkies28.K28Q014.datum017.root Elkies28.K28Q014.datum018.root Elkies28.K28Q014.datum019.root
    23034 23035 23036
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum017 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum017 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum017 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23034, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum018 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum018 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum018 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23035, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum019 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum019 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum019 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23036, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137504) =
      [(23034, 2), (23035, 2), (23036, 2)])

/-- Fully split scalar CSR row 137505, above 262271. -/
theorem row_137505 : ordinaryPi (FullData.A.row (137505 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 262271) := ⟨Elkies28.K28Q014.datum022.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137505 : Fin 149155) 262271
    Elkies28.K28Q014.datum022.translatedRoot Elkies28.K28Q014.datum023.translatedRoot Elkies28.K28Q014.datum024.translatedRoot
    Elkies28.K28Q014.datum022.exponent Elkies28.K28Q014.datum023.exponent Elkies28.K28Q014.datum024.exponent
    Elkies28.K28Q014.datum022.root Elkies28.K28Q014.datum023.root Elkies28.K28Q014.datum024.root
    23039 23040 23041
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum022 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum022 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum022 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23039, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum023 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum023 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum023 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23040, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum024 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum024 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum024 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23041, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137505) =
      [(23039, 2), (23040, 2), (23041, 2)])

/-- Fully split scalar CSR row 137506, above 262337. -/
theorem row_137506 : ordinaryPi (FullData.A.row (137506 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 262337) := ⟨Elkies28.K28Q014.datum027.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137506 : Fin 149155) 262337
    Elkies28.K28Q014.datum027.translatedRoot Elkies28.K28Q014.datum028.translatedRoot Elkies28.K28Q014.datum029.translatedRoot
    Elkies28.K28Q014.datum027.exponent Elkies28.K28Q014.datum028.exponent Elkies28.K28Q014.datum029.exponent
    Elkies28.K28Q014.datum027.root Elkies28.K28Q014.datum028.root Elkies28.K28Q014.datum029.root
    23044 23045 23046
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum027 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum027 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum027 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23044, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum028 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum028 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum028 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23045, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum029 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum029 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum029 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23046, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137506) =
      [(23044, 2), (23045, 2), (23046, 2)])

/-- Fully split scalar CSR row 137507, above 262369. -/
theorem row_137507 : ordinaryPi (FullData.A.row (137507 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 262369) := ⟨Elkies28.K28Q014.datum031.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137507 : Fin 149155) 262369
    Elkies28.K28Q014.datum031.translatedRoot Elkies28.K28Q014.datum032.translatedRoot Elkies28.K28Q014.datum033.translatedRoot
    Elkies28.K28Q014.datum031.exponent Elkies28.K28Q014.datum032.exponent Elkies28.K28Q014.datum033.exponent
    Elkies28.K28Q014.datum031.root Elkies28.K28Q014.datum032.root Elkies28.K28Q014.datum033.root
    23048 23049 23050
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum031 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum031 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum031 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23048, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum032 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum032 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum032 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23049, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum033 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum033 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum033 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23050, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137507) =
      [(23048, 2), (23049, 2), (23050, 2)])

/-- Fully split scalar CSR row 137508, above 262597. -/
theorem row_137508 : ordinaryPi (FullData.A.row (137508 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 262597) := ⟨Elkies28.K28Q014.datum042.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137508 : Fin 149155) 262597
    Elkies28.K28Q014.datum042.translatedRoot Elkies28.K28Q014.datum043.translatedRoot Elkies28.K28Q014.datum044.translatedRoot
    Elkies28.K28Q014.datum042.exponent Elkies28.K28Q014.datum043.exponent Elkies28.K28Q014.datum044.exponent
    Elkies28.K28Q014.datum042.root Elkies28.K28Q014.datum043.root Elkies28.K28Q014.datum044.root
    23059 23060 23061
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum042 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum042 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum042 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23059, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum043 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum043 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum043 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23060, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum044 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum044 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum044 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23061, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137508) =
      [(23059, 2), (23060, 2), (23061, 2)])

/-- Fully split scalar CSR row 137509, above 262627. -/
theorem row_137509 : ordinaryPi (FullData.A.row (137509 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 262627) := ⟨Elkies28.K28Q014.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137509 : Fin 149155) 262627
    Elkies28.K28Q014.datum046.translatedRoot Elkies28.K28Q014.datum047.translatedRoot Elkies28.K28Q014.datum048.translatedRoot
    Elkies28.K28Q014.datum046.exponent Elkies28.K28Q014.datum047.exponent Elkies28.K28Q014.datum048.exponent
    Elkies28.K28Q014.datum046.root Elkies28.K28Q014.datum047.root Elkies28.K28Q014.datum048.root
    23063 23064 23065
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum046 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum046 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum046 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23063, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum047 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum047 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum047 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23064, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum048 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum048 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum048 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23065, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137509) =
      [(23063, 2), (23064, 2), (23065, 2)])

/-- Fully split scalar CSR row 137510, above 262747. -/
theorem row_137510 : ordinaryPi (FullData.A.row (137510 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 262747) := ⟨Elkies28.K28Q014.datum054.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137510 : Fin 149155) 262747
    Elkies28.K28Q014.datum054.translatedRoot Elkies28.K28Q014.datum055.translatedRoot Elkies28.K28Q014.datum056.translatedRoot
    Elkies28.K28Q014.datum054.exponent Elkies28.K28Q014.datum055.exponent Elkies28.K28Q014.datum056.exponent
    Elkies28.K28Q014.datum054.root Elkies28.K28Q014.datum055.root Elkies28.K28Q014.datum056.root
    23071 23072 23073
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum054 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum054 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum054 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23071, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum055 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum055 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum055 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23072, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum056 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum056 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum056 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23073, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137510) =
      [(23071, 2), (23072, 2), (23073, 2)])

/-- Fully split scalar CSR row 137511, above 262783. -/
theorem row_137511 : ordinaryPi (FullData.A.row (137511 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 262783) := ⟨Elkies28.K28Q014.datum057.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137511 : Fin 149155) 262783
    Elkies28.K28Q014.datum057.translatedRoot Elkies28.K28Q014.datum058.translatedRoot Elkies28.K28Q014.datum059.translatedRoot
    Elkies28.K28Q014.datum057.exponent Elkies28.K28Q014.datum058.exponent Elkies28.K28Q014.datum059.exponent
    Elkies28.K28Q014.datum057.root Elkies28.K28Q014.datum058.root Elkies28.K28Q014.datum059.root
    23074 23075 23076
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum057 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum057 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum057 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23074, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum058 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum058 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum058 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23075, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum059 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum059 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum059 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23076, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137511) =
      [(23074, 2), (23075, 2), (23076, 2)])

/-- Fully split scalar CSR row 137512, above 262853. -/
theorem row_137512 : ordinaryPi (FullData.A.row (137512 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 262853) := ⟨Elkies28.K28Q014.datum062.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137512 : Fin 149155) 262853
    Elkies28.K28Q014.datum062.translatedRoot Elkies28.K28Q014.datum063.translatedRoot Elkies28.K28Q014.datum064.translatedRoot
    Elkies28.K28Q014.datum062.exponent Elkies28.K28Q014.datum063.exponent Elkies28.K28Q014.datum064.exponent
    Elkies28.K28Q014.datum062.root Elkies28.K28Q014.datum063.root Elkies28.K28Q014.datum064.root
    23079 23080 23081
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum062 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum062 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum062 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23079, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum063 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum063 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum063 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23080, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum064 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum064 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum064 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23081, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137512) =
      [(23079, 2), (23080, 2), (23081, 2)])

/-- Fully split scalar CSR row 137513, above 262937. -/
theorem row_137513 : ordinaryPi (FullData.A.row (137513 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 262937) := ⟨Elkies28.K28Q014.datum066.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137513 : Fin 149155) 262937
    Elkies28.K28Q014.datum066.translatedRoot Elkies28.K28Q014.datum067.translatedRoot Elkies28.K28Q014.datum068.translatedRoot
    Elkies28.K28Q014.datum066.exponent Elkies28.K28Q014.datum067.exponent Elkies28.K28Q014.datum068.exponent
    Elkies28.K28Q014.datum066.root Elkies28.K28Q014.datum067.root Elkies28.K28Q014.datum068.root
    23083 23084 23085
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum066 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum066 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum066 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23083, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum067 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum067 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum067 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23084, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum068 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum068 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum068 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23085, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137513) =
      [(23083, 2), (23084, 2), (23085, 2)])

/-- Fully split scalar CSR row 137514, above 263257. -/
theorem row_137514 : ordinaryPi (FullData.A.row (137514 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 263257) := ⟨Elkies28.K28Q014.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137514 : Fin 149155) 263257
    Elkies28.K28Q014.datum084.translatedRoot Elkies28.K28Q014.datum085.translatedRoot Elkies28.K28Q014.datum086.translatedRoot
    Elkies28.K28Q014.datum084.exponent Elkies28.K28Q014.datum085.exponent Elkies28.K28Q014.datum086.exponent
    Elkies28.K28Q014.datum084.root Elkies28.K28Q014.datum085.root Elkies28.K28Q014.datum086.root
    23101 23102 23103
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum084 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum084 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum084 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23101, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum085 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum085 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum085 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum086 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum086 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum086 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23103, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137514) =
      [(23101, 2), (23102, 2), (23103, 2)])

/-- Fully split scalar CSR row 137515, above 263293. -/
theorem row_137515 : ordinaryPi (FullData.A.row (137515 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 263293) := ⟨Elkies28.K28Q014.datum088.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137515 : Fin 149155) 263293
    Elkies28.K28Q014.datum088.translatedRoot Elkies28.K28Q014.datum089.translatedRoot Elkies28.K28Q014.datum090.translatedRoot
    Elkies28.K28Q014.datum088.exponent Elkies28.K28Q014.datum089.exponent Elkies28.K28Q014.datum090.exponent
    Elkies28.K28Q014.datum088.root Elkies28.K28Q014.datum089.root Elkies28.K28Q014.datum090.root
    23105 23106 23107
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum088 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum088 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum088 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23105, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum089 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum089 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum089 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23106, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum090 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum090 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum090 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23107, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137515) =
      [(23105, 2), (23106, 2), (23107, 2)])

/-- Fully split scalar CSR row 137516, above 263303. -/
theorem row_137516 : ordinaryPi (FullData.A.row (137516 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 263303) := ⟨Elkies28.K28Q014.datum091.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137516 : Fin 149155) 263303
    Elkies28.K28Q014.datum091.translatedRoot Elkies28.K28Q014.datum092.translatedRoot Elkies28.K28Q014.datum093.translatedRoot
    Elkies28.K28Q014.datum091.exponent Elkies28.K28Q014.datum092.exponent Elkies28.K28Q014.datum093.exponent
    Elkies28.K28Q014.datum091.root Elkies28.K28Q014.datum092.root Elkies28.K28Q014.datum093.root
    23108 23109 23110
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum091 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum091 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum091 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23108, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum092 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum092 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum092 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23109, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum093 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum093 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum093 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23110, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137516) =
      [(23108, 2), (23109, 2), (23110, 2)])

/-- Fully split scalar CSR row 137517, above 263387. -/
theorem row_137517 : ordinaryPi (FullData.A.row (137517 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 263387) := ⟨Elkies28.K28Q014.datum097.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137517 : Fin 149155) 263387
    Elkies28.K28Q014.datum097.translatedRoot Elkies28.K28Q014.datum098.translatedRoot Elkies28.K28Q014.datum099.translatedRoot
    Elkies28.K28Q014.datum097.exponent Elkies28.K28Q014.datum098.exponent Elkies28.K28Q014.datum099.exponent
    Elkies28.K28Q014.datum097.root Elkies28.K28Q014.datum098.root Elkies28.K28Q014.datum099.root
    23114 23115 23116
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum097 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum097 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum097 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23114, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum098 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum098 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum098 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23115, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum099 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum099 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum099 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23116, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137517) =
      [(23114, 2), (23115, 2), (23116, 2)])

/-- Fully split scalar CSR row 137518, above 263503. -/
theorem row_137518 : ordinaryPi (FullData.A.row (137518 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 263503) := ⟨Elkies28.K28Q014.datum102.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137518 : Fin 149155) 263503
    Elkies28.K28Q014.datum102.translatedRoot Elkies28.K28Q014.datum103.translatedRoot Elkies28.K28Q014.datum104.translatedRoot
    Elkies28.K28Q014.datum102.exponent Elkies28.K28Q014.datum103.exponent Elkies28.K28Q014.datum104.exponent
    Elkies28.K28Q014.datum102.root Elkies28.K28Q014.datum103.root Elkies28.K28Q014.datum104.root
    23119 23120 23121
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum102 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum102 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum102 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23119, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum103 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum103 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum103 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23120, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum104 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum104 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum104 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23121, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137518) =
      [(23119, 2), (23120, 2), (23121, 2)])

/-- Fully split scalar CSR row 137519, above 263513. -/
theorem row_137519 : ordinaryPi (FullData.A.row (137519 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 263513) := ⟨Elkies28.K28Q014.datum105.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137519 : Fin 149155) 263513
    Elkies28.K28Q014.datum105.translatedRoot Elkies28.K28Q014.datum106.translatedRoot Elkies28.K28Q014.datum107.translatedRoot
    Elkies28.K28Q014.datum105.exponent Elkies28.K28Q014.datum106.exponent Elkies28.K28Q014.datum107.exponent
    Elkies28.K28Q014.datum105.root Elkies28.K28Q014.datum106.root Elkies28.K28Q014.datum107.root
    23122 23123 23124
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum105 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum105 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum105 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23122, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum106 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum106 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum106 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23123, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum107 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum107 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum107 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23124, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137519) =
      [(23122, 2), (23123, 2), (23124, 2)])

/-- Fully split scalar CSR row 137520, above 263597. -/
theorem row_137520 : ordinaryPi (FullData.A.row (137520 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 263597) := ⟨Elkies28.K28Q014.datum115.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137520 : Fin 149155) 263597
    Elkies28.K28Q014.datum115.translatedRoot Elkies28.K28Q014.datum116.translatedRoot Elkies28.K28Q014.datum117.translatedRoot
    Elkies28.K28Q014.datum115.exponent Elkies28.K28Q014.datum116.exponent Elkies28.K28Q014.datum117.exponent
    Elkies28.K28Q014.datum115.root Elkies28.K28Q014.datum116.root Elkies28.K28Q014.datum117.root
    23132 23133 23134
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum115 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum115 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum115 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23132, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum116 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum116 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum116 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23133, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum117 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum117 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum117 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23134, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137520) =
      [(23132, 2), (23133, 2), (23134, 2)])

/-- Fully split scalar CSR row 137521, above 263609. -/
theorem row_137521 : ordinaryPi (FullData.A.row (137521 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 263609) := ⟨Elkies28.K28Q014.datum118.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137521 : Fin 149155) 263609
    Elkies28.K28Q014.datum118.translatedRoot Elkies28.K28Q014.datum119.translatedRoot Elkies28.K28Q014.datum120.translatedRoot
    Elkies28.K28Q014.datum118.exponent Elkies28.K28Q014.datum119.exponent Elkies28.K28Q014.datum120.exponent
    Elkies28.K28Q014.datum118.root Elkies28.K28Q014.datum119.root Elkies28.K28Q014.datum120.root
    23135 23136 23137
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum118 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum118 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum118 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23135, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum119 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum119 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum119 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23136, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum120 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum120 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum120 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23137, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137521) =
      [(23135, 2), (23136, 2), (23137, 2)])

/-- Fully split scalar CSR row 137522, above 263803. -/
theorem row_137522 : ordinaryPi (FullData.A.row (137522 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 263803) := ⟨Elkies28.K28Q014.datum125.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137522 : Fin 149155) 263803
    Elkies28.K28Q014.datum125.translatedRoot Elkies28.K28Q014.datum126.translatedRoot Elkies28.K28Q014.datum127.translatedRoot
    Elkies28.K28Q014.datum125.exponent Elkies28.K28Q014.datum126.exponent Elkies28.K28Q014.datum127.exponent
    Elkies28.K28Q014.datum125.root Elkies28.K28Q014.datum126.root Elkies28.K28Q014.datum127.root
    23142 23143 23144
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum125 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum125 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum125 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23142, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum126 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum126 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum126 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23143, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum127 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum127 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum127 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23144, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137522) =
      [(23142, 2), (23143, 2), (23144, 2)])

/-- Fully split scalar CSR row 137523, above 263869. -/
theorem row_137523 : ordinaryPi (FullData.A.row (137523 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 263869) := ⟨Elkies28.K28Q014.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137523 : Fin 149155) 263869
    Elkies28.K28Q014.datum134.translatedRoot Elkies28.K28Q014.datum135.translatedRoot Elkies28.K28Q014.datum136.translatedRoot
    Elkies28.K28Q014.datum134.exponent Elkies28.K28Q014.datum135.exponent Elkies28.K28Q014.datum136.exponent
    Elkies28.K28Q014.datum134.root Elkies28.K28Q014.datum135.root Elkies28.K28Q014.datum136.root
    23151 23152 23153
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum134 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum134 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum134 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23151, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum135 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum135 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum135 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23152, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum136 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum136 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum136 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23153, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137523) =
      [(23151, 2), (23152, 2), (23153, 2)])

/-- Fully split scalar CSR row 137524, above 263909. -/
theorem row_137524 : ordinaryPi (FullData.A.row (137524 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 263909) := ⟨Elkies28.K28Q014.datum139.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137524 : Fin 149155) 263909
    Elkies28.K28Q014.datum139.translatedRoot Elkies28.K28Q014.datum140.translatedRoot Elkies28.K28Q014.datum141.translatedRoot
    Elkies28.K28Q014.datum139.exponent Elkies28.K28Q014.datum140.exponent Elkies28.K28Q014.datum141.exponent
    Elkies28.K28Q014.datum139.root Elkies28.K28Q014.datum140.root Elkies28.K28Q014.datum141.root
    23156 23157 23158
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum139 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum139 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum139 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23156, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum140 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum140 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum140 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23157, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum141 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum141 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum141 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23158, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137524) =
      [(23156, 2), (23157, 2), (23158, 2)])

/-- Fully split scalar CSR row 137525, above 263933. -/
theorem row_137525 : ordinaryPi (FullData.A.row (137525 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 263933) := ⟨Elkies28.K28Q014.datum143.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137525 : Fin 149155) 263933
    Elkies28.K28Q014.datum143.translatedRoot Elkies28.K28Q014.datum144.translatedRoot Elkies28.K28Q014.datum145.translatedRoot
    Elkies28.K28Q014.datum143.exponent Elkies28.K28Q014.datum144.exponent Elkies28.K28Q014.datum145.exponent
    Elkies28.K28Q014.datum143.root Elkies28.K28Q014.datum144.root Elkies28.K28Q014.datum145.root
    23160 23161 23162
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum143 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum143 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum143 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23160, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum144 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum144 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum144 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum145 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum145 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum145 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23162, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137525) =
      [(23160, 2), (23161, 2), (23162, 2)])

/-- Fully split scalar CSR row 137526, above 263951. -/
theorem row_137526 : ordinaryPi (FullData.A.row (137526 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 263951) := ⟨Elkies28.K28Q014.datum147.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137526 : Fin 149155) 263951
    Elkies28.K28Q014.datum147.translatedRoot Elkies28.K28Q014.datum148.translatedRoot Elkies28.K28Q014.datum149.translatedRoot
    Elkies28.K28Q014.datum147.exponent Elkies28.K28Q014.datum148.exponent Elkies28.K28Q014.datum149.exponent
    Elkies28.K28Q014.datum147.root Elkies28.K28Q014.datum148.root Elkies28.K28Q014.datum149.root
    23164 23165 23166
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum147 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum147 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum147 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23164, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum148 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum148 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum148 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23165, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum149 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum149 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum149 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23166, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137526) =
      [(23164, 2), (23165, 2), (23166, 2)])

/-- Fully split scalar CSR row 137527, above 264053. -/
theorem row_137527 : ordinaryPi (FullData.A.row (137527 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 264053) := ⟨Elkies28.K28Q014.datum154.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137527 : Fin 149155) 264053
    Elkies28.K28Q014.datum154.translatedRoot Elkies28.K28Q014.datum155.translatedRoot Elkies28.K28Q014.datum156.translatedRoot
    Elkies28.K28Q014.datum154.exponent Elkies28.K28Q014.datum155.exponent Elkies28.K28Q014.datum156.exponent
    Elkies28.K28Q014.datum154.root Elkies28.K28Q014.datum155.root Elkies28.K28Q014.datum156.root
    23171 23172 23173
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum154 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum154 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum154 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23171, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum155 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum155 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum155 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23172, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum156 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum156 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum156 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23173, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137527) =
      [(23171, 2), (23172, 2), (23173, 2)])

/-- Fully split scalar CSR row 137528, above 264113. -/
theorem row_137528 : ordinaryPi (FullData.A.row (137528 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 264113) := ⟨Elkies28.K28Q014.datum159.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137528 : Fin 149155) 264113
    Elkies28.K28Q014.datum159.translatedRoot Elkies28.K28Q014.datum160.translatedRoot Elkies28.K28Q014.datum161.translatedRoot
    Elkies28.K28Q014.datum159.exponent Elkies28.K28Q014.datum160.exponent Elkies28.K28Q014.datum161.exponent
    Elkies28.K28Q014.datum159.root Elkies28.K28Q014.datum160.root Elkies28.K28Q014.datum161.root
    23176 23177 23178
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum159 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum159 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum159 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23176, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum160 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum160 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum160 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23177, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum161 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum161 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum161 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23178, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137528) =
      [(23176, 2), (23177, 2), (23178, 2)])

/-- Fully split scalar CSR row 137529, above 264221. -/
theorem row_137529 : ordinaryPi (FullData.A.row (137529 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 264221) := ⟨Elkies28.K28Q014.datum165.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137529 : Fin 149155) 264221
    Elkies28.K28Q014.datum165.translatedRoot Elkies28.K28Q014.datum166.translatedRoot Elkies28.K28Q014.datum167.translatedRoot
    Elkies28.K28Q014.datum165.exponent Elkies28.K28Q014.datum166.exponent Elkies28.K28Q014.datum167.exponent
    Elkies28.K28Q014.datum165.root Elkies28.K28Q014.datum166.root Elkies28.K28Q014.datum167.root
    23182 23183 23184
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum165 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum165 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum165 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23182, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum166 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum166 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum166 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23183, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum167 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum167 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum167 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23184, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137529) =
      [(23182, 2), (23183, 2), (23184, 2)])

/-- Fully split scalar CSR row 137530, above 264343. -/
theorem row_137530 : ordinaryPi (FullData.A.row (137530 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 264343) := ⟨Elkies28.K28Q014.datum171.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137530 : Fin 149155) 264343
    Elkies28.K28Q014.datum171.translatedRoot Elkies28.K28Q014.datum172.translatedRoot Elkies28.K28Q014.datum173.translatedRoot
    Elkies28.K28Q014.datum171.exponent Elkies28.K28Q014.datum172.exponent Elkies28.K28Q014.datum173.exponent
    Elkies28.K28Q014.datum171.root Elkies28.K28Q014.datum172.root Elkies28.K28Q014.datum173.root
    23188 23189 23190
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum171 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum171 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum171 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23188, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum172 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum172 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum172 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23189, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum173 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum173 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum173 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23190, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137530) =
      [(23188, 2), (23189, 2), (23190, 2)])

/-- Fully split scalar CSR row 137531, above 264443. -/
theorem row_137531 : ordinaryPi (FullData.A.row (137531 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 264443) := ⟨Elkies28.K28Q014.datum176.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137531 : Fin 149155) 264443
    Elkies28.K28Q014.datum176.translatedRoot Elkies28.K28Q014.datum177.translatedRoot Elkies28.K28Q014.datum178.translatedRoot
    Elkies28.K28Q014.datum176.exponent Elkies28.K28Q014.datum177.exponent Elkies28.K28Q014.datum178.exponent
    Elkies28.K28Q014.datum176.root Elkies28.K28Q014.datum177.root Elkies28.K28Q014.datum178.root
    23193 23194 23195
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum176 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum176 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum176 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23193, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum177 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum177 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum177 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23194, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum178 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum178 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum178 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23195, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137531) =
      [(23193, 2), (23194, 2), (23195, 2)])

/-- Fully split scalar CSR row 137532, above 264553. -/
theorem row_137532 : ordinaryPi (FullData.A.row (137532 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 264553) := ⟨Elkies28.K28Q014.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137532 : Fin 149155) 264553
    Elkies28.K28Q014.datum181.translatedRoot Elkies28.K28Q014.datum182.translatedRoot Elkies28.K28Q014.datum183.translatedRoot
    Elkies28.K28Q014.datum181.exponent Elkies28.K28Q014.datum182.exponent Elkies28.K28Q014.datum183.exponent
    Elkies28.K28Q014.datum181.root Elkies28.K28Q014.datum182.root Elkies28.K28Q014.datum183.root
    23198 23199 23200
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum181 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum181 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum181 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23198, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum182 ∈ Elkies28.K28C115.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum182 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum182 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23199, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum183 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum183 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum183 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23200, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137532) =
      [(23198, 2), (23199, 2), (23200, 2)])

/-- Fully split scalar CSR row 137533, above 264601. -/
theorem row_137533 : ordinaryPi (FullData.A.row (137533 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 264601) := ⟨Elkies28.K28Q014.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137533 : Fin 149155) 264601
    Elkies28.K28Q014.datum185.translatedRoot Elkies28.K28Q014.datum186.translatedRoot Elkies28.K28Q014.datum187.translatedRoot
    Elkies28.K28Q014.datum185.exponent Elkies28.K28Q014.datum186.exponent Elkies28.K28Q014.datum187.exponent
    Elkies28.K28Q014.datum185.root Elkies28.K28Q014.datum186.root Elkies28.K28Q014.datum187.root
    23202 23203 23204
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum185 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum185 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum185 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23202, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum186 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum186 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum186 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23203, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum187 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum187 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum187 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23204, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137533) =
      [(23202, 2), (23203, 2), (23204, 2)])

/-- Fully split scalar CSR row 137534, above 264763. -/
theorem row_137534 : ordinaryPi (FullData.A.row (137534 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 264763) := ⟨Elkies28.K28Q014.datum193.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137534 : Fin 149155) 264763
    Elkies28.K28Q014.datum193.translatedRoot Elkies28.K28Q014.datum194.translatedRoot Elkies28.K28Q014.datum195.translatedRoot
    Elkies28.K28Q014.datum193.exponent Elkies28.K28Q014.datum194.exponent Elkies28.K28Q014.datum195.exponent
    Elkies28.K28Q014.datum193.root Elkies28.K28Q014.datum194.root Elkies28.K28Q014.datum195.root
    23210 23211 23212
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum193 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum193 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum193 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23210, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum194 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum194 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum194 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23211, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum195 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum195 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum195 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23212, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137534) =
      [(23210, 2), (23211, 2), (23212, 2)])

/-- Fully split scalar CSR row 137535, above 264827. -/
theorem row_137535 : ordinaryPi (FullData.A.row (137535 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 264827) := ⟨Elkies28.K28Q014.datum198.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137535 : Fin 149155) 264827
    Elkies28.K28Q014.datum198.translatedRoot Elkies28.K28Q014.datum199.translatedRoot Elkies28.K28Q014.datum200.translatedRoot
    Elkies28.K28Q014.datum198.exponent Elkies28.K28Q014.datum199.exponent Elkies28.K28Q014.datum200.exponent
    Elkies28.K28Q014.datum198.root Elkies28.K28Q014.datum199.root Elkies28.K28Q014.datum200.root
    23215 23216 23217
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum198 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum198 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum198 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23215, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum199 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum199 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum199 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23216, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum200 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum200 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum200 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23217, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137535) =
      [(23215, 2), (23216, 2), (23217, 2)])

/-- Fully split scalar CSR row 137536, above 264893. -/
theorem row_137536 : ordinaryPi (FullData.A.row (137536 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 264893) := ⟨Elkies28.K28Q014.datum203.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137536 : Fin 149155) 264893
    Elkies28.K28Q014.datum203.translatedRoot Elkies28.K28Q014.datum204.translatedRoot Elkies28.K28Q014.datum205.translatedRoot
    Elkies28.K28Q014.datum203.exponent Elkies28.K28Q014.datum204.exponent Elkies28.K28Q014.datum205.exponent
    Elkies28.K28Q014.datum203.root Elkies28.K28Q014.datum204.root Elkies28.K28Q014.datum205.root
    23220 23221 23222
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum203 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum203 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum203 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23220, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum204 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum204 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum204 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum205 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum205 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum205 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23222, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137536) =
      [(23220, 2), (23221, 2), (23222, 2)])

/-- Fully split scalar CSR row 137537, above 264899. -/
theorem row_137537 : ordinaryPi (FullData.A.row (137537 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 264899) := ⟨Elkies28.K28Q014.datum206.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137537 : Fin 149155) 264899
    Elkies28.K28Q014.datum206.translatedRoot Elkies28.K28Q014.datum207.translatedRoot Elkies28.K28Q014.datum208.translatedRoot
    Elkies28.K28Q014.datum206.exponent Elkies28.K28Q014.datum207.exponent Elkies28.K28Q014.datum208.exponent
    Elkies28.K28Q014.datum206.root Elkies28.K28Q014.datum207.root Elkies28.K28Q014.datum208.root
    23223 23224 23225
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum206 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum206 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum206 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23223, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum207 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum207 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum207 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23224, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum208 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum208 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum208 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23225, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137537) =
      [(23223, 2), (23224, 2), (23225, 2)])

/-- Fully split scalar CSR row 137538, above 264977. -/
theorem row_137538 : ordinaryPi (FullData.A.row (137538 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 264977) := ⟨Elkies28.K28Q014.datum214.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137538 : Fin 149155) 264977
    Elkies28.K28Q014.datum214.translatedRoot Elkies28.K28Q014.datum215.translatedRoot Elkies28.K28Q014.datum216.translatedRoot
    Elkies28.K28Q014.datum214.exponent Elkies28.K28Q014.datum215.exponent Elkies28.K28Q014.datum216.exponent
    Elkies28.K28Q014.datum214.root Elkies28.K28Q014.datum215.root Elkies28.K28Q014.datum216.root
    23231 23232 23233
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum214 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum214 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum214 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23231, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum215 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum215 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum215 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23232, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum216 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum216 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum216 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23233, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137538) =
      [(23231, 2), (23232, 2), (23233, 2)])

/-- Fully split scalar CSR row 137539, above 264991. -/
theorem row_137539 : ordinaryPi (FullData.A.row (137539 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 264991) := ⟨Elkies28.K28Q014.datum217.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137539 : Fin 149155) 264991
    Elkies28.K28Q014.datum217.translatedRoot Elkies28.K28Q014.datum218.translatedRoot Elkies28.K28Q014.datum219.translatedRoot
    Elkies28.K28Q014.datum217.exponent Elkies28.K28Q014.datum218.exponent Elkies28.K28Q014.datum219.exponent
    Elkies28.K28Q014.datum217.root Elkies28.K28Q014.datum218.root Elkies28.K28Q014.datum219.root
    23234 23235 23236
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum217 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum217 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum217 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23234, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum218 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum218 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum218 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23235, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum219 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum219 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum219 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23236, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137539) =
      [(23234, 2), (23235, 2), (23236, 2)])

/-- Fully split scalar CSR row 137540, above 265193. -/
theorem row_137540 : ordinaryPi (FullData.A.row (137540 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 265193) := ⟨Elkies28.K28Q014.datum228.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137540 : Fin 149155) 265193
    Elkies28.K28Q014.datum228.translatedRoot Elkies28.K28Q014.datum229.translatedRoot Elkies28.K28Q014.datum230.translatedRoot
    Elkies28.K28Q014.datum228.exponent Elkies28.K28Q014.datum229.exponent Elkies28.K28Q014.datum230.exponent
    Elkies28.K28Q014.datum228.root Elkies28.K28Q014.datum229.root Elkies28.K28Q014.datum230.root
    23245 23246 23247
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum228 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum228 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum228 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23245, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum229 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum229 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum229 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23246, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum230 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum230 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum230 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23247, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137540) =
      [(23245, 2), (23246, 2), (23247, 2)])

/-- Fully split scalar CSR row 137541, above 265273. -/
theorem row_137541 : ordinaryPi (FullData.A.row (137541 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 265273) := ⟨Elkies28.K28Q014.datum235.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137541 : Fin 149155) 265273
    Elkies28.K28Q014.datum235.translatedRoot Elkies28.K28Q014.datum236.translatedRoot Elkies28.K28Q014.datum237.translatedRoot
    Elkies28.K28Q014.datum235.exponent Elkies28.K28Q014.datum236.exponent Elkies28.K28Q014.datum237.exponent
    Elkies28.K28Q014.datum235.root Elkies28.K28Q014.datum236.root Elkies28.K28Q014.datum237.root
    23252 23253 23254
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum235 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum235 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum235 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23252, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum236 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum236 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum236 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23253, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum237 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum237 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum237 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23254, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137541) =
      [(23252, 2), (23253, 2), (23254, 2)])

/-- Fully split scalar CSR row 137542, above 265277. -/
theorem row_137542 : ordinaryPi (FullData.A.row (137542 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 265277) := ⟨Elkies28.K28Q014.datum238.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137542 : Fin 149155) 265277
    Elkies28.K28Q014.datum238.translatedRoot Elkies28.K28Q014.datum239.translatedRoot Elkies28.K28Q014.datum240.translatedRoot
    Elkies28.K28Q014.datum238.exponent Elkies28.K28Q014.datum239.exponent Elkies28.K28Q014.datum240.exponent
    Elkies28.K28Q014.datum238.root Elkies28.K28Q014.datum239.root Elkies28.K28Q014.datum240.root
    23255 23256 23257
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum238 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum238 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum238 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23255, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum239 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum239 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum239 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23256, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum240 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum240 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum240 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23257, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137542) =
      [(23255, 2), (23256, 2), (23257, 2)])

/-- Fully split scalar CSR row 137543, above 265567. -/
theorem row_137543 : ordinaryPi (FullData.A.row (137543 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 265567) := ⟨Elkies28.K28Q014.datum251.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137543 : Fin 149155) 265567
    Elkies28.K28Q014.datum251.translatedRoot Elkies28.K28Q014.datum252.translatedRoot Elkies28.K28Q014.datum253.translatedRoot
    Elkies28.K28Q014.datum251.exponent Elkies28.K28Q014.datum252.exponent Elkies28.K28Q014.datum253.exponent
    Elkies28.K28Q014.datum251.root Elkies28.K28Q014.datum252.root Elkies28.K28Q014.datum253.root
    23268 23269 23270
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum251 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum251 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum251 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23268, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum252 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum252 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum252 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23269, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum253 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum253 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum253 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23270, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137543) =
      [(23268, 2), (23269, 2), (23270, 2)])

/-- Fully split scalar CSR row 137544, above 265703. -/
theorem row_137544 : ordinaryPi (FullData.A.row (137544 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 265703) := ⟨Elkies28.K28Q014.datum257.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137544 : Fin 149155) 265703
    Elkies28.K28Q014.datum257.translatedRoot Elkies28.K28Q014.datum258.translatedRoot Elkies28.K28Q014.datum259.translatedRoot
    Elkies28.K28Q014.datum257.exponent Elkies28.K28Q014.datum258.exponent Elkies28.K28Q014.datum259.exponent
    Elkies28.K28Q014.datum257.root Elkies28.K28Q014.datum258.root Elkies28.K28Q014.datum259.root
    23274 23275 23276
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum257 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum257 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum257 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23274, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum258 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum258 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum258 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23275, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum259 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum259 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum259 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23276, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137544) =
      [(23274, 2), (23275, 2), (23276, 2)])

/-- Fully split scalar CSR row 137545, above 265711. -/
theorem row_137545 : ordinaryPi (FullData.A.row (137545 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 265711) := ⟨Elkies28.K28Q014.datum261.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137545 : Fin 149155) 265711
    Elkies28.K28Q014.datum261.translatedRoot Elkies28.K28Q014.datum262.translatedRoot Elkies28.K28Q014.datum263.translatedRoot
    Elkies28.K28Q014.datum261.exponent Elkies28.K28Q014.datum262.exponent Elkies28.K28Q014.datum263.exponent
    Elkies28.K28Q014.datum261.root Elkies28.K28Q014.datum262.root Elkies28.K28Q014.datum263.root
    23278 23279 23280
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum261 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum261 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum261 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23278, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum262 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum262 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum262 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23279, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum263 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum263 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum263 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23280, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137545) =
      [(23278, 2), (23279, 2), (23280, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
