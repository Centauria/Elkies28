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
/-- Fully split scalar CSR row 141446, above 569903. -/
theorem row_141446 : ordinaryPi (FullData.A.row (141446 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 569903) := ⟨Elkies28.K28Q073.datum106.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141446 : Fin 149155) 569903
    Elkies28.K28Q073.datum106.translatedRoot Elkies28.K28Q073.datum107.translatedRoot Elkies28.K28Q073.datum108.translatedRoot
    Elkies28.K28Q073.datum106.exponent Elkies28.K28Q073.datum107.exponent Elkies28.K28Q073.datum108.exponent
    Elkies28.K28Q073.datum106.root Elkies28.K28Q073.datum107.root Elkies28.K28Q073.datum108.root
    46723 46724 46725
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum106 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum106 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum106 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46723, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum107 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum107 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum107 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46724, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum108 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum108 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum108 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46725, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141446) =
      [(46723, 2), (46724, 2), (46725, 2)])

/-- Fully split scalar CSR row 141447, above 570071. -/
theorem row_141447 : ordinaryPi (FullData.A.row (141447 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 570071) := ⟨Elkies28.K28Q073.datum114.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141447 : Fin 149155) 570071
    Elkies28.K28Q073.datum114.translatedRoot Elkies28.K28Q073.datum115.translatedRoot Elkies28.K28Q073.datum116.translatedRoot
    Elkies28.K28Q073.datum114.exponent Elkies28.K28Q073.datum115.exponent Elkies28.K28Q073.datum116.exponent
    Elkies28.K28Q073.datum114.root Elkies28.K28Q073.datum115.root Elkies28.K28Q073.datum116.root
    46731 46732 46733
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum114 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum114 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum114 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46731, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum115 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum115 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum115 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46732, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum116 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum116 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum116 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46733, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141447) =
      [(46731, 2), (46732, 2), (46733, 2)])

/-- Fully split scalar CSR row 141448, above 570077. -/
theorem row_141448 : ordinaryPi (FullData.A.row (141448 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 570077) := ⟨Elkies28.K28Q073.datum117.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141448 : Fin 149155) 570077
    Elkies28.K28Q073.datum117.translatedRoot Elkies28.K28Q073.datum118.translatedRoot Elkies28.K28Q073.datum119.translatedRoot
    Elkies28.K28Q073.datum117.exponent Elkies28.K28Q073.datum118.exponent Elkies28.K28Q073.datum119.exponent
    Elkies28.K28Q073.datum117.root Elkies28.K28Q073.datum118.root Elkies28.K28Q073.datum119.root
    46734 46735 46736
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum117 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum117 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum117 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46734, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum118 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum118 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum118 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46735, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum119 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum119 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum119 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46736, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141448) =
      [(46734, 2), (46735, 2), (46736, 2)])

/-- Fully split scalar CSR row 141449, above 570083. -/
theorem row_141449 : ordinaryPi (FullData.A.row (141449 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 570083) := ⟨Elkies28.K28Q073.datum120.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141449 : Fin 149155) 570083
    Elkies28.K28Q073.datum120.translatedRoot Elkies28.K28Q073.datum121.translatedRoot Elkies28.K28Q073.datum122.translatedRoot
    Elkies28.K28Q073.datum120.exponent Elkies28.K28Q073.datum121.exponent Elkies28.K28Q073.datum122.exponent
    Elkies28.K28Q073.datum120.root Elkies28.K28Q073.datum121.root Elkies28.K28Q073.datum122.root
    46737 46738 46739
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum120 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum120 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum120 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46737, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum121 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum121 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum121 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46738, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum122 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum122 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum122 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46739, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141449) =
      [(46737, 2), (46738, 2), (46739, 2)])

/-- Fully split scalar CSR row 141450, above 570161. -/
theorem row_141450 : ordinaryPi (FullData.A.row (141450 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 570161) := ⟨Elkies28.K28Q073.datum128.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141450 : Fin 149155) 570161
    Elkies28.K28Q073.datum128.translatedRoot Elkies28.K28Q073.datum129.translatedRoot Elkies28.K28Q073.datum130.translatedRoot
    Elkies28.K28Q073.datum128.exponent Elkies28.K28Q073.datum129.exponent Elkies28.K28Q073.datum130.exponent
    Elkies28.K28Q073.datum128.root Elkies28.K28Q073.datum129.root Elkies28.K28Q073.datum130.root
    46745 46746 46747
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum128 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum128 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum128 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46745, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum129 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum129 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum129 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46746, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum130 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum130 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum130 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46747, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141450) =
      [(46745, 2), (46746, 2), (46747, 2)])

/-- Fully split scalar CSR row 141451, above 570217. -/
theorem row_141451 : ordinaryPi (FullData.A.row (141451 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 570217) := ⟨Elkies28.K28Q073.datum133.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141451 : Fin 149155) 570217
    Elkies28.K28Q073.datum133.translatedRoot Elkies28.K28Q073.datum134.translatedRoot Elkies28.K28Q073.datum135.translatedRoot
    Elkies28.K28Q073.datum133.exponent Elkies28.K28Q073.datum134.exponent Elkies28.K28Q073.datum135.exponent
    Elkies28.K28Q073.datum133.root Elkies28.K28Q073.datum134.root Elkies28.K28Q073.datum135.root
    46750 46751 46752
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum133 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum133 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum133 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46750, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum134 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum134 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum134 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46751, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum135 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum135 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum135 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46752, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141451) =
      [(46750, 2), (46751, 2), (46752, 2)])

/-- Fully split scalar CSR row 141452, above 570233. -/
theorem row_141452 : ordinaryPi (FullData.A.row (141452 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 570233) := ⟨Elkies28.K28Q073.datum137.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141452 : Fin 149155) 570233
    Elkies28.K28Q073.datum137.translatedRoot Elkies28.K28Q073.datum138.translatedRoot Elkies28.K28Q073.datum139.translatedRoot
    Elkies28.K28Q073.datum137.exponent Elkies28.K28Q073.datum138.exponent Elkies28.K28Q073.datum139.exponent
    Elkies28.K28Q073.datum137.root Elkies28.K28Q073.datum138.root Elkies28.K28Q073.datum139.root
    46754 46755 46756
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum137 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum137 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum137 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46754, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum138 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum138 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum138 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46755, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum139 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum139 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum139 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46756, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141452) =
      [(46754, 2), (46755, 2), (46756, 2)])

/-- Fully split scalar CSR row 141453, above 570407. -/
theorem row_141453 : ordinaryPi (FullData.A.row (141453 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 570407) := ⟨Elkies28.K28Q073.datum145.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141453 : Fin 149155) 570407
    Elkies28.K28Q073.datum145.translatedRoot Elkies28.K28Q073.datum146.translatedRoot Elkies28.K28Q073.datum147.translatedRoot
    Elkies28.K28Q073.datum145.exponent Elkies28.K28Q073.datum146.exponent Elkies28.K28Q073.datum147.exponent
    Elkies28.K28Q073.datum145.root Elkies28.K28Q073.datum146.root Elkies28.K28Q073.datum147.root
    46762 46763 46764
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum145 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum145 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum145 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46762, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum146 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum146 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum146 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46763, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum147 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum147 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum147 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46764, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141453) =
      [(46762, 2), (46763, 2), (46764, 2)])

/-- Fully split scalar CSR row 141454, above 570419. -/
theorem row_141454 : ordinaryPi (FullData.A.row (141454 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 570419) := ⟨Elkies28.K28Q073.datum148.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141454 : Fin 149155) 570419
    Elkies28.K28Q073.datum148.translatedRoot Elkies28.K28Q073.datum149.translatedRoot Elkies28.K28Q073.datum150.translatedRoot
    Elkies28.K28Q073.datum148.exponent Elkies28.K28Q073.datum149.exponent Elkies28.K28Q073.datum150.exponent
    Elkies28.K28Q073.datum148.root Elkies28.K28Q073.datum149.root Elkies28.K28Q073.datum150.root
    46765 46766 46767
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum148 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum148 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum148 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46765, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum149 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum149 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum149 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46766, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum150 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum150 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum150 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46767, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141454) =
      [(46765, 2), (46766, 2), (46767, 2)])

/-- Fully split scalar CSR row 141455, above 570491. -/
theorem row_141455 : ordinaryPi (FullData.A.row (141455 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 570491) := ⟨Elkies28.K28Q073.datum155.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141455 : Fin 149155) 570491
    Elkies28.K28Q073.datum155.translatedRoot Elkies28.K28Q073.datum156.translatedRoot Elkies28.K28Q073.datum157.translatedRoot
    Elkies28.K28Q073.datum155.exponent Elkies28.K28Q073.datum156.exponent Elkies28.K28Q073.datum157.exponent
    Elkies28.K28Q073.datum155.root Elkies28.K28Q073.datum156.root Elkies28.K28Q073.datum157.root
    46772 46773 46774
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum155 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum155 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum155 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46772, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum156 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum156 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum156 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46773, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum157 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum157 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum157 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46774, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141455) =
      [(46772, 2), (46773, 2), (46774, 2)])

/-- Fully split scalar CSR row 141456, above 570509. -/
theorem row_141456 : ordinaryPi (FullData.A.row (141456 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 570509) := ⟨Elkies28.K28Q073.datum160.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141456 : Fin 149155) 570509
    Elkies28.K28Q073.datum160.translatedRoot Elkies28.K28Q073.datum161.translatedRoot Elkies28.K28Q073.datum162.translatedRoot
    Elkies28.K28Q073.datum160.exponent Elkies28.K28Q073.datum161.exponent Elkies28.K28Q073.datum162.exponent
    Elkies28.K28Q073.datum160.root Elkies28.K28Q073.datum161.root Elkies28.K28Q073.datum162.root
    46777 46778 46779
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum160 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum160 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum160 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46777, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum161 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum161 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum161 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46778, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum162 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum162 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum162 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46779, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141456) =
      [(46777, 2), (46778, 2), (46779, 2)])

/-- Fully split scalar CSR row 141457, above 570511. -/
theorem row_141457 : ordinaryPi (FullData.A.row (141457 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 570511) := ⟨Elkies28.K28Q073.datum163.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141457 : Fin 149155) 570511
    Elkies28.K28Q073.datum163.translatedRoot Elkies28.K28Q073.datum164.translatedRoot Elkies28.K28Q073.datum165.translatedRoot
    Elkies28.K28Q073.datum163.exponent Elkies28.K28Q073.datum164.exponent Elkies28.K28Q073.datum165.exponent
    Elkies28.K28Q073.datum163.root Elkies28.K28Q073.datum164.root Elkies28.K28Q073.datum165.root
    46780 46781 46782
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum163 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum163 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum163 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum164 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum164 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum164 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46781, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum165 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum165 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum165 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46782, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141457) =
      [(46780, 2), (46781, 2), (46782, 2)])

/-- Fully split scalar CSR row 141458, above 570569. -/
theorem row_141458 : ordinaryPi (FullData.A.row (141458 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 570569) := ⟨Elkies28.K28Q073.datum171.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141458 : Fin 149155) 570569
    Elkies28.K28Q073.datum171.translatedRoot Elkies28.K28Q073.datum172.translatedRoot Elkies28.K28Q073.datum173.translatedRoot
    Elkies28.K28Q073.datum171.exponent Elkies28.K28Q073.datum172.exponent Elkies28.K28Q073.datum173.exponent
    Elkies28.K28Q073.datum171.root Elkies28.K28Q073.datum172.root Elkies28.K28Q073.datum173.root
    46788 46789 46790
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum171 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum171 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum171 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46788, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum172 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum172 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum172 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46789, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum173 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum173 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum173 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46790, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141458) =
      [(46788, 2), (46789, 2), (46790, 2)])

/-- Fully split scalar CSR row 141459, above 570601. -/
theorem row_141459 : ordinaryPi (FullData.A.row (141459 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 570601) := ⟨Elkies28.K28Q073.datum174.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141459 : Fin 149155) 570601
    Elkies28.K28Q073.datum174.translatedRoot Elkies28.K28Q073.datum175.translatedRoot Elkies28.K28Q073.datum176.translatedRoot
    Elkies28.K28Q073.datum174.exponent Elkies28.K28Q073.datum175.exponent Elkies28.K28Q073.datum176.exponent
    Elkies28.K28Q073.datum174.root Elkies28.K28Q073.datum175.root Elkies28.K28Q073.datum176.root
    46791 46792 46793
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum174 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum174 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum174 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46791, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum175 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum175 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum175 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46792, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum176 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum176 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum176 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46793, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141459) =
      [(46791, 2), (46792, 2), (46793, 2)])

/-- Fully split scalar CSR row 141460, above 570643. -/
theorem row_141460 : ordinaryPi (FullData.A.row (141460 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 570643) := ⟨Elkies28.K28Q073.datum178.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141460 : Fin 149155) 570643
    Elkies28.K28Q073.datum178.translatedRoot Elkies28.K28Q073.datum179.translatedRoot Elkies28.K28Q073.datum180.translatedRoot
    Elkies28.K28Q073.datum178.exponent Elkies28.K28Q073.datum179.exponent Elkies28.K28Q073.datum180.exponent
    Elkies28.K28Q073.datum178.root Elkies28.K28Q073.datum179.root Elkies28.K28Q073.datum180.root
    46795 46796 46797
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum178 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum178 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum178 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46795, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum179 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum179 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum179 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46796, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum180 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum180 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum180 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46797, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141460) =
      [(46795, 2), (46796, 2), (46797, 2)])

/-- Fully split scalar CSR row 141461, above 570671. -/
theorem row_141461 : ordinaryPi (FullData.A.row (141461 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 570671) := ⟨Elkies28.K28Q073.datum182.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141461 : Fin 149155) 570671
    Elkies28.K28Q073.datum182.translatedRoot Elkies28.K28Q073.datum183.translatedRoot Elkies28.K28Q073.datum184.translatedRoot
    Elkies28.K28Q073.datum182.exponent Elkies28.K28Q073.datum183.exponent Elkies28.K28Q073.datum184.exponent
    Elkies28.K28Q073.datum182.root Elkies28.K28Q073.datum183.root Elkies28.K28Q073.datum184.root
    46799 46800 46801
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum182 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum182 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum182 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46799, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum183 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum183 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum183 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46800, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum184 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum184 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum184 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46801, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141461) =
      [(46799, 2), (46800, 2), (46801, 2)])

/-- Fully split scalar CSR row 141462, above 570737. -/
theorem row_141462 : ordinaryPi (FullData.A.row (141462 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 570737) := ⟨Elkies28.K28Q073.datum188.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141462 : Fin 149155) 570737
    Elkies28.K28Q073.datum188.translatedRoot Elkies28.K28Q073.datum189.translatedRoot Elkies28.K28Q073.datum190.translatedRoot
    Elkies28.K28Q073.datum188.exponent Elkies28.K28Q073.datum189.exponent Elkies28.K28Q073.datum190.exponent
    Elkies28.K28Q073.datum188.root Elkies28.K28Q073.datum189.root Elkies28.K28Q073.datum190.root
    46805 46806 46807
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum188 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum188 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum188 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46805, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum189 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum189 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum189 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46806, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum190 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum190 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum190 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46807, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141462) =
      [(46805, 2), (46806, 2), (46807, 2)])

/-- Fully split scalar CSR row 141463, above 570839. -/
theorem row_141463 : ordinaryPi (FullData.A.row (141463 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 570839) := ⟨Elkies28.K28Q073.datum193.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141463 : Fin 149155) 570839
    Elkies28.K28Q073.datum193.translatedRoot Elkies28.K28Q073.datum194.translatedRoot Elkies28.K28Q073.datum195.translatedRoot
    Elkies28.K28Q073.datum193.exponent Elkies28.K28Q073.datum194.exponent Elkies28.K28Q073.datum195.exponent
    Elkies28.K28Q073.datum193.root Elkies28.K28Q073.datum194.root Elkies28.K28Q073.datum195.root
    46810 46811 46812
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum193 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum193 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum193 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46810, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum194 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum194 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum194 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46811, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum195 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum195 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum195 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46812, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141463) =
      [(46810, 2), (46811, 2), (46812, 2)])

/-- Fully split scalar CSR row 141464, above 570841. -/
theorem row_141464 : ordinaryPi (FullData.A.row (141464 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 570841) := ⟨Elkies28.K28Q073.datum196.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141464 : Fin 149155) 570841
    Elkies28.K28Q073.datum196.translatedRoot Elkies28.K28Q073.datum197.translatedRoot Elkies28.K28Q073.datum198.translatedRoot
    Elkies28.K28Q073.datum196.exponent Elkies28.K28Q073.datum197.exponent Elkies28.K28Q073.datum198.exponent
    Elkies28.K28Q073.datum196.root Elkies28.K28Q073.datum197.root Elkies28.K28Q073.datum198.root
    46813 46814 46815
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum196 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum196 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum196 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46813, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum197 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum197 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum197 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46814, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum198 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum198 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum198 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46815, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141464) =
      [(46813, 2), (46814, 2), (46815, 2)])

/-- Fully split scalar CSR row 141465, above 570887. -/
theorem row_141465 : ordinaryPi (FullData.A.row (141465 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 570887) := ⟨Elkies28.K28Q073.datum201.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141465 : Fin 149155) 570887
    Elkies28.K28Q073.datum201.translatedRoot Elkies28.K28Q073.datum202.translatedRoot Elkies28.K28Q073.datum203.translatedRoot
    Elkies28.K28Q073.datum201.exponent Elkies28.K28Q073.datum202.exponent Elkies28.K28Q073.datum203.exponent
    Elkies28.K28Q073.datum201.root Elkies28.K28Q073.datum202.root Elkies28.K28Q073.datum203.root
    46818 46819 46820
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum201 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum201 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum201 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46818, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum202 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum202 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum202 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46819, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum203 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum203 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum203 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46820, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141465) =
      [(46818, 2), (46819, 2), (46820, 2)])

/-- Fully split scalar CSR row 141466, above 570949. -/
theorem row_141466 : ordinaryPi (FullData.A.row (141466 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 570949) := ⟨Elkies28.K28Q073.datum204.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141466 : Fin 149155) 570949
    Elkies28.K28Q073.datum204.translatedRoot Elkies28.K28Q073.datum205.translatedRoot Elkies28.K28Q073.datum206.translatedRoot
    Elkies28.K28Q073.datum204.exponent Elkies28.K28Q073.datum205.exponent Elkies28.K28Q073.datum206.exponent
    Elkies28.K28Q073.datum204.root Elkies28.K28Q073.datum205.root Elkies28.K28Q073.datum206.root
    46821 46822 46823
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum204 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum204 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum204 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46821, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum205 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum205 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum205 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46822, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum206 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum206 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum206 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46823, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141466) =
      [(46821, 2), (46822, 2), (46823, 2)])

/-- Fully split scalar CSR row 141467, above 570991. -/
theorem row_141467 : ordinaryPi (FullData.A.row (141467 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 570991) := ⟨Elkies28.K28Q073.datum209.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141467 : Fin 149155) 570991
    Elkies28.K28Q073.datum209.translatedRoot Elkies28.K28Q073.datum210.translatedRoot Elkies28.K28Q073.datum211.translatedRoot
    Elkies28.K28Q073.datum209.exponent Elkies28.K28Q073.datum210.exponent Elkies28.K28Q073.datum211.exponent
    Elkies28.K28Q073.datum209.root Elkies28.K28Q073.datum210.root Elkies28.K28Q073.datum211.root
    46826 46827 46828
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum209 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum209 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum209 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46826, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum210 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum210 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum210 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46827, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum211 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum211 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum211 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46828, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141467) =
      [(46826, 2), (46827, 2), (46828, 2)])

/-- Fully split scalar CSR row 141468, above 571037. -/
theorem row_141468 : ordinaryPi (FullData.A.row (141468 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 571037) := ⟨Elkies28.K28Q073.datum213.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141468 : Fin 149155) 571037
    Elkies28.K28Q073.datum213.translatedRoot Elkies28.K28Q073.datum214.translatedRoot Elkies28.K28Q073.datum215.translatedRoot
    Elkies28.K28Q073.datum213.exponent Elkies28.K28Q073.datum214.exponent Elkies28.K28Q073.datum215.exponent
    Elkies28.K28Q073.datum213.root Elkies28.K28Q073.datum214.root Elkies28.K28Q073.datum215.root
    46830 46831 46832
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum213 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum213 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum213 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46830, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum214 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum214 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum214 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46831, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum215 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum215 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum215 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46832, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141468) =
      [(46830, 2), (46831, 2), (46832, 2)])

/-- Fully split scalar CSR row 141469, above 571093. -/
theorem row_141469 : ordinaryPi (FullData.A.row (141469 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 571093) := ⟨Elkies28.K28Q073.datum217.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141469 : Fin 149155) 571093
    Elkies28.K28Q073.datum217.translatedRoot Elkies28.K28Q073.datum218.translatedRoot Elkies28.K28Q073.datum219.translatedRoot
    Elkies28.K28Q073.datum217.exponent Elkies28.K28Q073.datum218.exponent Elkies28.K28Q073.datum219.exponent
    Elkies28.K28Q073.datum217.root Elkies28.K28Q073.datum218.root Elkies28.K28Q073.datum219.root
    46834 46835 46836
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum217 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum217 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum217 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46834, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum218 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum218 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum218 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46835, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum219 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum219 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum219 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46836, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141469) =
      [(46834, 2), (46835, 2), (46836, 2)])

/-- Fully split scalar CSR row 141470, above 571133. -/
theorem row_141470 : ordinaryPi (FullData.A.row (141470 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 571133) := ⟨Elkies28.K28Q073.datum221.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141470 : Fin 149155) 571133
    Elkies28.K28Q073.datum221.translatedRoot Elkies28.K28Q073.datum222.translatedRoot Elkies28.K28Q073.datum223.translatedRoot
    Elkies28.K28Q073.datum221.exponent Elkies28.K28Q073.datum222.exponent Elkies28.K28Q073.datum223.exponent
    Elkies28.K28Q073.datum221.root Elkies28.K28Q073.datum222.root Elkies28.K28Q073.datum223.root
    46838 46839 46840
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum221 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum221 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum221 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46838, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum222 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum222 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum222 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46839, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum223 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum223 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum223 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46840, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141470) =
      [(46838, 2), (46839, 2), (46840, 2)])

/-- Fully split scalar CSR row 141471, above 571147. -/
theorem row_141471 : ordinaryPi (FullData.A.row (141471 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 571147) := ⟨Elkies28.K28Q073.datum224.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141471 : Fin 149155) 571147
    Elkies28.K28Q073.datum224.translatedRoot Elkies28.K28Q073.datum225.translatedRoot Elkies28.K28Q073.datum226.translatedRoot
    Elkies28.K28Q073.datum224.exponent Elkies28.K28Q073.datum225.exponent Elkies28.K28Q073.datum226.exponent
    Elkies28.K28Q073.datum224.root Elkies28.K28Q073.datum225.root Elkies28.K28Q073.datum226.root
    46841 46842 46843
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum224 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum224 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum224 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46841, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum225 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum225 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum225 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46842, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum226 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum226 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum226 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46843, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141471) =
      [(46841, 2), (46842, 2), (46843, 2)])

/-- Fully split scalar CSR row 141472, above 571199. -/
theorem row_141472 : ordinaryPi (FullData.A.row (141472 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 571199) := ⟨Elkies28.K28Q073.datum228.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141472 : Fin 149155) 571199
    Elkies28.K28Q073.datum228.translatedRoot Elkies28.K28Q073.datum229.translatedRoot Elkies28.K28Q073.datum230.translatedRoot
    Elkies28.K28Q073.datum228.exponent Elkies28.K28Q073.datum229.exponent Elkies28.K28Q073.datum230.exponent
    Elkies28.K28Q073.datum228.root Elkies28.K28Q073.datum229.root Elkies28.K28Q073.datum230.root
    46845 46846 46847
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum228 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum228 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum228 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46845, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum229 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum229 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum229 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46846, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum230 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum230 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum230 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46847, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141472) =
      [(46845, 2), (46846, 2), (46847, 2)])

/-- Fully split scalar CSR row 141473, above 571201. -/
theorem row_141473 : ordinaryPi (FullData.A.row (141473 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 571201) := ⟨Elkies28.K28Q073.datum231.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141473 : Fin 149155) 571201
    Elkies28.K28Q073.datum231.translatedRoot Elkies28.K28Q073.datum232.translatedRoot Elkies28.K28Q073.datum233.translatedRoot
    Elkies28.K28Q073.datum231.exponent Elkies28.K28Q073.datum232.exponent Elkies28.K28Q073.datum233.exponent
    Elkies28.K28Q073.datum231.root Elkies28.K28Q073.datum232.root Elkies28.K28Q073.datum233.root
    46848 46849 46850
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum231 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum231 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum231 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46848, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum232 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum232 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum232 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum233 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum233 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum233 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46850, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141473) =
      [(46848, 2), (46849, 2), (46850, 2)])

/-- Fully split scalar CSR row 141474, above 571261. -/
theorem row_141474 : ordinaryPi (FullData.A.row (141474 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 571261) := ⟨Elkies28.K28Q073.datum238.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141474 : Fin 149155) 571261
    Elkies28.K28Q073.datum238.translatedRoot Elkies28.K28Q073.datum239.translatedRoot Elkies28.K28Q073.datum240.translatedRoot
    Elkies28.K28Q073.datum238.exponent Elkies28.K28Q073.datum239.exponent Elkies28.K28Q073.datum240.exponent
    Elkies28.K28Q073.datum238.root Elkies28.K28Q073.datum239.root Elkies28.K28Q073.datum240.root
    46855 46856 46857
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum238 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum238 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum238 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46855, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum239 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum239 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum239 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46856, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum240 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum240 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum240 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46857, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141474) =
      [(46855, 2), (46856, 2), (46857, 2)])

/-- Fully split scalar CSR row 141475, above 571279. -/
theorem row_141475 : ordinaryPi (FullData.A.row (141475 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 571279) := ⟨Elkies28.K28Q073.datum241.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141475 : Fin 149155) 571279
    Elkies28.K28Q073.datum241.translatedRoot Elkies28.K28Q073.datum242.translatedRoot Elkies28.K28Q073.datum243.translatedRoot
    Elkies28.K28Q073.datum241.exponent Elkies28.K28Q073.datum242.exponent Elkies28.K28Q073.datum243.exponent
    Elkies28.K28Q073.datum241.root Elkies28.K28Q073.datum242.root Elkies28.K28Q073.datum243.root
    46858 46859 46860
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum241 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum241 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum241 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum242 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum242 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum242 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46859, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum243 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum243 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum243 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46860, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141475) =
      [(46858, 2), (46859, 2), (46860, 2)])

/-- Fully split scalar CSR row 141476, above 571321. -/
theorem row_141476 : ordinaryPi (FullData.A.row (141476 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 571321) := ⟨Elkies28.K28Q073.datum245.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141476 : Fin 149155) 571321
    Elkies28.K28Q073.datum245.translatedRoot Elkies28.K28Q073.datum246.translatedRoot Elkies28.K28Q073.datum247.translatedRoot
    Elkies28.K28Q073.datum245.exponent Elkies28.K28Q073.datum246.exponent Elkies28.K28Q073.datum247.exponent
    Elkies28.K28Q073.datum245.root Elkies28.K28Q073.datum246.root Elkies28.K28Q073.datum247.root
    46862 46863 46864
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum245 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum245 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum245 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46862, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum246 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum246 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum246 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46863, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum247 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum247 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum247 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46864, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141476) =
      [(46862, 2), (46863, 2), (46864, 2)])

/-- Fully split scalar CSR row 141477, above 571331. -/
theorem row_141477 : ordinaryPi (FullData.A.row (141477 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 571331) := ⟨Elkies28.K28Q073.datum248.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141477 : Fin 149155) 571331
    Elkies28.K28Q073.datum248.translatedRoot Elkies28.K28Q073.datum249.translatedRoot Elkies28.K28Q073.datum250.translatedRoot
    Elkies28.K28Q073.datum248.exponent Elkies28.K28Q073.datum249.exponent Elkies28.K28Q073.datum250.exponent
    Elkies28.K28Q073.datum248.root Elkies28.K28Q073.datum249.root Elkies28.K28Q073.datum250.root
    46865 46866 46867
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum248 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum248 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum248 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46865, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum249 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum249 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum249 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46866, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum250 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum250 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum250 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46867, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141477) =
      [(46865, 2), (46866, 2), (46867, 2)])

/-- Fully split scalar CSR row 141478, above 571399. -/
theorem row_141478 : ordinaryPi (FullData.A.row (141478 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 571399) := ⟨Elkies28.K28Q073.datum254.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141478 : Fin 149155) 571399
    Elkies28.K28Q073.datum254.translatedRoot Elkies28.K28Q073.datum255.translatedRoot Elkies28.K28Q073.datum256.translatedRoot
    Elkies28.K28Q073.datum254.exponent Elkies28.K28Q073.datum255.exponent Elkies28.K28Q073.datum256.exponent
    Elkies28.K28Q073.datum254.root Elkies28.K28Q073.datum255.root Elkies28.K28Q073.datum256.root
    46871 46872 46873
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum254 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum254 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum254 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46871, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum255 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum255 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum255 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46872, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum256 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum256 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum256 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46873, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141478) =
      [(46871, 2), (46872, 2), (46873, 2)])

/-- Fully split scalar CSR row 141479, above 571741. -/
theorem row_141479 : ordinaryPi (FullData.A.row (141479 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 571741) := ⟨Elkies28.K28Q073.datum270.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141479 : Fin 149155) 571741
    Elkies28.K28Q073.datum270.translatedRoot Elkies28.K28Q073.datum271.translatedRoot Elkies28.K28Q073.datum272.translatedRoot
    Elkies28.K28Q073.datum270.exponent Elkies28.K28Q073.datum271.exponent Elkies28.K28Q073.datum272.exponent
    Elkies28.K28Q073.datum270.root Elkies28.K28Q073.datum271.root Elkies28.K28Q073.datum272.root
    46887 46888 46889
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum270 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum270 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum270 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46887, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum271 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum271 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum271 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46888, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum272 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum272 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum272 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46889, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141479) =
      [(46887, 2), (46888, 2), (46889, 2)])

/-- Fully split scalar CSR row 141480, above 571783. -/
theorem row_141480 : ordinaryPi (FullData.A.row (141480 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 571783) := ⟨Elkies28.K28Q073.datum273.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141480 : Fin 149155) 571783
    Elkies28.K28Q073.datum273.translatedRoot Elkies28.K28Q073.datum274.translatedRoot Elkies28.K28Q073.datum275.translatedRoot
    Elkies28.K28Q073.datum273.exponent Elkies28.K28Q073.datum274.exponent Elkies28.K28Q073.datum275.exponent
    Elkies28.K28Q073.datum273.root Elkies28.K28Q073.datum274.root Elkies28.K28Q073.datum275.root
    46890 46891 46892
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum273 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum273 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum273 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46890, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum274 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum274 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum274 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46891, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum275 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum275 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum275 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46892, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141480) =
      [(46890, 2), (46891, 2), (46892, 2)])

/-- Fully split scalar CSR row 141481, above 571871. -/
theorem row_141481 : ordinaryPi (FullData.A.row (141481 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 571871) := ⟨Elkies28.K28Q073.datum283.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141481 : Fin 149155) 571871
    Elkies28.K28Q073.datum283.translatedRoot Elkies28.K28Q073.datum284.translatedRoot Elkies28.K28Q073.datum285.translatedRoot
    Elkies28.K28Q073.datum283.exponent Elkies28.K28Q073.datum284.exponent Elkies28.K28Q073.datum285.exponent
    Elkies28.K28Q073.datum283.root Elkies28.K28Q073.datum284.root Elkies28.K28Q073.datum285.root
    46900 46901 46902
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum283 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum283 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum283 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46900, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum284 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum284 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum284 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46901, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum285 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum285 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum285 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46902, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141481) =
      [(46900, 2), (46901, 2), (46902, 2)])

/-- Fully split scalar CSR row 141482, above 571873. -/
theorem row_141482 : ordinaryPi (FullData.A.row (141482 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 571873) := ⟨Elkies28.K28Q073.datum286.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141482 : Fin 149155) 571873
    Elkies28.K28Q073.datum286.translatedRoot Elkies28.K28Q073.datum287.translatedRoot Elkies28.K28Q073.datum288.translatedRoot
    Elkies28.K28Q073.datum286.exponent Elkies28.K28Q073.datum287.exponent Elkies28.K28Q073.datum288.exponent
    Elkies28.K28Q073.datum286.root Elkies28.K28Q073.datum287.root Elkies28.K28Q073.datum288.root
    46903 46904 46905
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum286 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum286 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum286 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46903, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum287 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum287 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum287 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46904, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum288 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum288 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum288 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46905, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141482) =
      [(46903, 2), (46904, 2), (46905, 2)])

/-- Fully split scalar CSR row 141483, above 571933. -/
theorem row_141483 : ordinaryPi (FullData.A.row (141483 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 571933) := ⟨Elkies28.K28Q073.datum291.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141483 : Fin 149155) 571933
    Elkies28.K28Q073.datum291.translatedRoot Elkies28.K28Q073.datum292.translatedRoot Elkies28.K28Q073.datum293.translatedRoot
    Elkies28.K28Q073.datum291.exponent Elkies28.K28Q073.datum292.exponent Elkies28.K28Q073.datum293.exponent
    Elkies28.K28Q073.datum291.root Elkies28.K28Q073.datum292.root Elkies28.K28Q073.datum293.root
    46908 46909 46910
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum291 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum291 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum291 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46908, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum292 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum292 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum292 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46909, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum293 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum293 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum293 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46910, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141483) =
      [(46908, 2), (46909, 2), (46910, 2)])

/-- Fully split scalar CSR row 141484, above 571973. -/
theorem row_141484 : ordinaryPi (FullData.A.row (141484 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 571973) := ⟨Elkies28.K28Q073.datum295.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141484 : Fin 149155) 571973
    Elkies28.K28Q073.datum295.translatedRoot Elkies28.K28Q073.datum296.translatedRoot Elkies28.K28Q073.datum297.translatedRoot
    Elkies28.K28Q073.datum295.exponent Elkies28.K28Q073.datum296.exponent Elkies28.K28Q073.datum297.exponent
    Elkies28.K28Q073.datum295.root Elkies28.K28Q073.datum296.root Elkies28.K28Q073.datum297.root
    46912 46913 46914
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum295 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum295 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum295 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46912, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum296 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum296 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum296 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46913, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum297 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum297 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum297 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46914, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141484) =
      [(46912, 2), (46913, 2), (46914, 2)])

/-- Fully split scalar CSR row 141485, above 572063. -/
theorem row_141485 : ordinaryPi (FullData.A.row (141485 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 572063) := ⟨Elkies28.K28Q073.datum303.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141485 : Fin 149155) 572063
    Elkies28.K28Q073.datum303.translatedRoot Elkies28.K28Q073.datum304.translatedRoot Elkies28.K28Q073.datum305.translatedRoot
    Elkies28.K28Q073.datum303.exponent Elkies28.K28Q073.datum304.exponent Elkies28.K28Q073.datum305.exponent
    Elkies28.K28Q073.datum303.root Elkies28.K28Q073.datum304.root Elkies28.K28Q073.datum305.root
    46920 46921 46922
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum303 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum303 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum303 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46920, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum304 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum304 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum304 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46921, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum305 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum305 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum305 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46922, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141485) =
      [(46920, 2), (46921, 2), (46922, 2)])

/-- Fully split scalar CSR row 141486, above 572107. -/
theorem row_141486 : ordinaryPi (FullData.A.row (141486 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 572107) := ⟨Elkies28.K28Q073.datum308.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141486 : Fin 149155) 572107
    Elkies28.K28Q073.datum308.translatedRoot Elkies28.K28Q073.datum309.translatedRoot Elkies28.K28Q073.datum310.translatedRoot
    Elkies28.K28Q073.datum308.exponent Elkies28.K28Q073.datum309.exponent Elkies28.K28Q073.datum310.exponent
    Elkies28.K28Q073.datum308.root Elkies28.K28Q073.datum309.root Elkies28.K28Q073.datum310.root
    46925 46926 46927
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum308 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum308 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum308 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46925, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum309 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum309 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum309 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46926, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum310 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum310 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum310 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46927, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141486) =
      [(46925, 2), (46926, 2), (46927, 2)])

/-- Fully split scalar CSR row 141487, above 572207. -/
theorem row_141487 : ordinaryPi (FullData.A.row (141487 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 572207) := ⟨Elkies28.K28Q073.datum313.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141487 : Fin 149155) 572207
    Elkies28.K28Q073.datum313.translatedRoot Elkies28.K28Q073.datum314.translatedRoot Elkies28.K28Q073.datum315.translatedRoot
    Elkies28.K28Q073.datum313.exponent Elkies28.K28Q073.datum314.exponent Elkies28.K28Q073.datum315.exponent
    Elkies28.K28Q073.datum313.root Elkies28.K28Q073.datum314.root Elkies28.K28Q073.datum315.root
    46930 46931 46932
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum313 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum313 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum313 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46930, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum314 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum314 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum314 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46931, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum315 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum315 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum315 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46932, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141487) =
      [(46930, 2), (46931, 2), (46932, 2)])

/-- Fully split scalar CSR row 141488, above 572399. -/
theorem row_141488 : ordinaryPi (FullData.A.row (141488 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 572399) := ⟨Elkies28.K28Q073.datum324.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141488 : Fin 149155) 572399
    Elkies28.K28Q073.datum324.translatedRoot Elkies28.K28Q073.datum325.translatedRoot Elkies28.K28Q073.datum326.translatedRoot
    Elkies28.K28Q073.datum324.exponent Elkies28.K28Q073.datum325.exponent Elkies28.K28Q073.datum326.exponent
    Elkies28.K28Q073.datum324.root Elkies28.K28Q073.datum325.root Elkies28.K28Q073.datum326.root
    46941 46942 46943
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum324 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum324 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum324 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46941, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum325 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum325 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum325 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46942, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum326 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum326 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum326 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46943, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141488) =
      [(46941, 2), (46942, 2), (46943, 2)])

/-- Fully split scalar CSR row 141489, above 572437. -/
theorem row_141489 : ordinaryPi (FullData.A.row (141489 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 572437) := ⟨Elkies28.K28Q073.datum330.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141489 : Fin 149155) 572437
    Elkies28.K28Q073.datum330.translatedRoot Elkies28.K28Q073.datum331.translatedRoot Elkies28.K28Q073.datum332.translatedRoot
    Elkies28.K28Q073.datum330.exponent Elkies28.K28Q073.datum331.exponent Elkies28.K28Q073.datum332.exponent
    Elkies28.K28Q073.datum330.root Elkies28.K28Q073.datum331.root Elkies28.K28Q073.datum332.root
    46947 46948 46949
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum330 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum330 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum330 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46947, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum331 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum331 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum331 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46948, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum332 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum332 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum332 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46949, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141489) =
      [(46947, 2), (46948, 2), (46949, 2)])

/-- Fully split scalar CSR row 141490, above 572497. -/
theorem row_141490 : ordinaryPi (FullData.A.row (141490 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 572497) := ⟨Elkies28.K28Q073.datum333.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141490 : Fin 149155) 572497
    Elkies28.K28Q073.datum333.translatedRoot Elkies28.K28Q073.datum334.translatedRoot Elkies28.K28Q073.datum335.translatedRoot
    Elkies28.K28Q073.datum333.exponent Elkies28.K28Q073.datum334.exponent Elkies28.K28Q073.datum335.exponent
    Elkies28.K28Q073.datum333.root Elkies28.K28Q073.datum334.root Elkies28.K28Q073.datum335.root
    46950 46951 46952
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum333 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum333 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum333 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46950, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum334 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum334 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum334 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46951, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum335 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum335 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum335 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46952, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141490) =
      [(46950, 2), (46951, 2), (46952, 2)])

/-- Fully split scalar CSR row 141491, above 572587. -/
theorem row_141491 : ordinaryPi (FullData.A.row (141491 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 572587) := ⟨Elkies28.K28Q073.datum340.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141491 : Fin 149155) 572587
    Elkies28.K28Q073.datum340.translatedRoot Elkies28.K28Q073.datum341.translatedRoot Elkies28.K28Q073.datum342.translatedRoot
    Elkies28.K28Q073.datum340.exponent Elkies28.K28Q073.datum341.exponent Elkies28.K28Q073.datum342.exponent
    Elkies28.K28Q073.datum340.root Elkies28.K28Q073.datum341.root Elkies28.K28Q073.datum342.root
    46957 46958 46959
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum340 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum340 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum340 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46957, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum341 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum341 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum341 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46958, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum342 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum342 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum342 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46959, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141491) =
      [(46957, 2), (46958, 2), (46959, 2)])

/-- Fully split scalar CSR row 141492, above 572597. -/
theorem row_141492 : ordinaryPi (FullData.A.row (141492 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 572597) := ⟨Elkies28.K28Q073.datum343.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141492 : Fin 149155) 572597
    Elkies28.K28Q073.datum343.translatedRoot Elkies28.K28Q073.datum344.translatedRoot Elkies28.K28Q073.datum345.translatedRoot
    Elkies28.K28Q073.datum343.exponent Elkies28.K28Q073.datum344.exponent Elkies28.K28Q073.datum345.exponent
    Elkies28.K28Q073.datum343.root Elkies28.K28Q073.datum344.root Elkies28.K28Q073.datum345.root
    46960 46961 46962
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum343 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum343 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum343 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46960, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum344 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum344 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum344 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46961, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum345 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum345 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum345 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46962, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141492) =
      [(46960, 2), (46961, 2), (46962, 2)])

/-- Fully split scalar CSR row 141493, above 572609. -/
theorem row_141493 : ordinaryPi (FullData.A.row (141493 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 572609) := ⟨Elkies28.K28Q073.datum347.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141493 : Fin 149155) 572609
    Elkies28.K28Q073.datum347.translatedRoot Elkies28.K28Q073.datum348.translatedRoot Elkies28.K28Q073.datum349.translatedRoot
    Elkies28.K28Q073.datum347.exponent Elkies28.K28Q073.datum348.exponent Elkies28.K28Q073.datum349.exponent
    Elkies28.K28Q073.datum347.root Elkies28.K28Q073.datum348.root Elkies28.K28Q073.datum349.root
    46964 46965 46966
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum347 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum347 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum347 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46964, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum348 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum348 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum348 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46965, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum349 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum349 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum349 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46966, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141493) =
      [(46964, 2), (46965, 2), (46966, 2)])

/-- Fully split scalar CSR row 141494, above 572653. -/
theorem row_141494 : ordinaryPi (FullData.A.row (141494 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 572653) := ⟨Elkies28.K28Q073.datum353.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141494 : Fin 149155) 572653
    Elkies28.K28Q073.datum353.translatedRoot Elkies28.K28Q073.datum354.translatedRoot Elkies28.K28Q073.datum355.translatedRoot
    Elkies28.K28Q073.datum353.exponent Elkies28.K28Q073.datum354.exponent Elkies28.K28Q073.datum355.exponent
    Elkies28.K28Q073.datum353.root Elkies28.K28Q073.datum354.root Elkies28.K28Q073.datum355.root
    46970 46971 46972
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum353 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum353 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum353 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46970, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum354 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum354 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum354 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46971, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum355 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum355 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum355 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46972, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141494) =
      [(46970, 2), (46971, 2), (46972, 2)])

/-- Fully split scalar CSR row 141495, above 572657. -/
theorem row_141495 : ordinaryPi (FullData.A.row (141495 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 572657) := ⟨Elkies28.K28Q073.datum356.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141495 : Fin 149155) 572657
    Elkies28.K28Q073.datum356.translatedRoot Elkies28.K28Q073.datum357.translatedRoot Elkies28.K28Q073.datum358.translatedRoot
    Elkies28.K28Q073.datum356.exponent Elkies28.K28Q073.datum357.exponent Elkies28.K28Q073.datum358.exponent
    Elkies28.K28Q073.datum356.root Elkies28.K28Q073.datum357.root Elkies28.K28Q073.datum358.root
    46973 46974 46975
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum356 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum356 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum356 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46973, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum357 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum357 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum357 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46974, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum358 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum358 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum358 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46975, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141495) =
      [(46973, 2), (46974, 2), (46975, 2)])

/-- Fully split scalar CSR row 141496, above 572683. -/
theorem row_141496 : ordinaryPi (FullData.A.row (141496 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 572683) := ⟨Elkies28.K28Q073.datum360.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141496 : Fin 149155) 572683
    Elkies28.K28Q073.datum360.translatedRoot Elkies28.K28Q073.datum361.translatedRoot Elkies28.K28Q073.datum362.translatedRoot
    Elkies28.K28Q073.datum360.exponent Elkies28.K28Q073.datum361.exponent Elkies28.K28Q073.datum362.exponent
    Elkies28.K28Q073.datum360.root Elkies28.K28Q073.datum361.root Elkies28.K28Q073.datum362.root
    46977 46978 46979
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum360 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum360 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum360 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46977, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum361 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum361 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum361 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46978, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum362 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum362 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum362 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46979, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141496) =
      [(46977, 2), (46978, 2), (46979, 2)])

/-- Fully split scalar CSR row 141497, above 572699. -/
theorem row_141497 : ordinaryPi (FullData.A.row (141497 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 572699) := ⟨Elkies28.K28Q073.datum363.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141497 : Fin 149155) 572699
    Elkies28.K28Q073.datum363.translatedRoot Elkies28.K28Q073.datum364.translatedRoot Elkies28.K28Q073.datum365.translatedRoot
    Elkies28.K28Q073.datum363.exponent Elkies28.K28Q073.datum364.exponent Elkies28.K28Q073.datum365.exponent
    Elkies28.K28Q073.datum363.root Elkies28.K28Q073.datum364.root Elkies28.K28Q073.datum365.root
    46980 46981 46982
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum363 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum363 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum363 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46980, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum364 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum364 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum364 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46981, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum365 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum365 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum365 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46982, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141497) =
      [(46980, 2), (46981, 2), (46982, 2)])

/-- Fully split scalar CSR row 141498, above 572807. -/
theorem row_141498 : ordinaryPi (FullData.A.row (141498 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 572807) := ⟨Elkies28.K28Q073.datum369.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141498 : Fin 149155) 572807
    Elkies28.K28Q073.datum369.translatedRoot Elkies28.K28Q073.datum370.translatedRoot Elkies28.K28Q073.datum371.translatedRoot
    Elkies28.K28Q073.datum369.exponent Elkies28.K28Q073.datum370.exponent Elkies28.K28Q073.datum371.exponent
    Elkies28.K28Q073.datum369.root Elkies28.K28Q073.datum370.root Elkies28.K28Q073.datum371.root
    46986 46987 46988
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum369 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum369 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum369 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46986, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum370 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum370 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum370 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46987, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum371 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum371 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum371 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46988, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141498) =
      [(46986, 2), (46987, 2), (46988, 2)])

/-- Fully split scalar CSR row 141499, above 572813. -/
theorem row_141499 : ordinaryPi (FullData.A.row (141499 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 572813) := ⟨Elkies28.K28Q073.datum372.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141499 : Fin 149155) 572813
    Elkies28.K28Q073.datum372.translatedRoot Elkies28.K28Q073.datum373.translatedRoot Elkies28.K28Q073.datum374.translatedRoot
    Elkies28.K28Q073.datum372.exponent Elkies28.K28Q073.datum373.exponent Elkies28.K28Q073.datum374.exponent
    Elkies28.K28Q073.datum372.root Elkies28.K28Q073.datum373.root Elkies28.K28Q073.datum374.root
    46989 46990 46991
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum372 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum372 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum372 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46989, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum373 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum373 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum373 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46990, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum374 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum374 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum374 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46991, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141499) =
      [(46989, 2), (46990, 2), (46991, 2)])

/-- Fully split scalar CSR row 141500, above 572821. -/
theorem row_141500 : ordinaryPi (FullData.A.row (141500 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 572821) := ⟨Elkies28.K28Q073.datum375.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141500 : Fin 149155) 572821
    Elkies28.K28Q073.datum375.translatedRoot Elkies28.K28Q073.datum376.translatedRoot Elkies28.K28Q073.datum377.translatedRoot
    Elkies28.K28Q073.datum375.exponent Elkies28.K28Q073.datum376.exponent Elkies28.K28Q073.datum377.exponent
    Elkies28.K28Q073.datum375.root Elkies28.K28Q073.datum376.root Elkies28.K28Q073.datum377.root
    46992 46993 46994
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum375 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum375 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum375 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46992, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum376 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum376 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum376 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46993, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum377 ∈ Elkies28.K28C234.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum377 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum377 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46994, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141500) =
      [(46992, 2), (46993, 2), (46994, 2)])

/-- Fully split scalar CSR row 141501, above 572927. -/
theorem row_141501 : ordinaryPi (FullData.A.row (141501 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 572927) := ⟨Elkies28.K28Q073.datum384.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141501 : Fin 149155) 572927
    Elkies28.K28Q073.datum384.translatedRoot Elkies28.K28Q073.datum385.translatedRoot Elkies28.K28Q073.datum386.translatedRoot
    Elkies28.K28Q073.datum384.exponent Elkies28.K28Q073.datum385.exponent Elkies28.K28Q073.datum386.exponent
    Elkies28.K28Q073.datum384.root Elkies28.K28Q073.datum385.root Elkies28.K28Q073.datum386.root
    47001 47002 47003
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum384 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum384 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum384 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47001, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum385 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum385 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum385 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47002, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum386 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum386 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum386 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47003, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141501) =
      [(47001, 2), (47002, 2), (47003, 2)])

/-- Fully split scalar CSR row 141502, above 573007. -/
theorem row_141502 : ordinaryPi (FullData.A.row (141502 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 573007) := ⟨Elkies28.K28Q073.datum392.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141502 : Fin 149155) 573007
    Elkies28.K28Q073.datum392.translatedRoot Elkies28.K28Q073.datum393.translatedRoot Elkies28.K28Q073.datum394.translatedRoot
    Elkies28.K28Q073.datum392.exponent Elkies28.K28Q073.datum393.exponent Elkies28.K28Q073.datum394.exponent
    Elkies28.K28Q073.datum392.root Elkies28.K28Q073.datum393.root Elkies28.K28Q073.datum394.root
    47009 47010 47011
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum392 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum392 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum392 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47009, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum393 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum393 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum393 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47010, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum394 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum394 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum394 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47011, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141502) =
      [(47009, 2), (47010, 2), (47011, 2)])

/-- Fully split scalar CSR row 141503, above 573179. -/
theorem row_141503 : ordinaryPi (FullData.A.row (141503 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 573179) := ⟨Elkies28.K28Q074.datum002.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141503 : Fin 149155) 573179
    Elkies28.K28Q074.datum002.translatedRoot Elkies28.K28Q074.datum003.translatedRoot Elkies28.K28Q074.datum004.translatedRoot
    Elkies28.K28Q074.datum002.exponent Elkies28.K28Q074.datum003.exponent Elkies28.K28Q074.datum004.exponent
    Elkies28.K28Q074.datum002.root Elkies28.K28Q074.datum003.root Elkies28.K28Q074.datum004.root
    47019 47020 47021
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum002 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum002 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum002 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47019, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum003 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum003 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum003 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47020, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum004 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum004 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum004 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47021, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141503) =
      [(47019, 2), (47020, 2), (47021, 2)])

/-- Fully split scalar CSR row 141504, above 573197. -/
theorem row_141504 : ordinaryPi (FullData.A.row (141504 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 573197) := ⟨Elkies28.K28Q074.datum005.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141504 : Fin 149155) 573197
    Elkies28.K28Q074.datum005.translatedRoot Elkies28.K28Q074.datum006.translatedRoot Elkies28.K28Q074.datum007.translatedRoot
    Elkies28.K28Q074.datum005.exponent Elkies28.K28Q074.datum006.exponent Elkies28.K28Q074.datum007.exponent
    Elkies28.K28Q074.datum005.root Elkies28.K28Q074.datum006.root Elkies28.K28Q074.datum007.root
    47022 47023 47024
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum005 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum005 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum005 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47022, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum006 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum006 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum006 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47023, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum007 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum007 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum007 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47024, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141504) =
      [(47022, 2), (47023, 2), (47024, 2)])

/-- Fully split scalar CSR row 141505, above 573277. -/
theorem row_141505 : ordinaryPi (FullData.A.row (141505 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 573277) := ⟨Elkies28.K28Q074.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141505 : Fin 149155) 573277
    Elkies28.K28Q074.datum009.translatedRoot Elkies28.K28Q074.datum010.translatedRoot Elkies28.K28Q074.datum011.translatedRoot
    Elkies28.K28Q074.datum009.exponent Elkies28.K28Q074.datum010.exponent Elkies28.K28Q074.datum011.exponent
    Elkies28.K28Q074.datum009.root Elkies28.K28Q074.datum010.root Elkies28.K28Q074.datum011.root
    47026 47027 47028
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum009 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum009 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum009 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47026, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum010 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum010 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum010 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47027, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum011 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum011 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum011 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47028, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141505) =
      [(47026, 2), (47027, 2), (47028, 2)])

/-- Fully split scalar CSR row 141506, above 573379. -/
theorem row_141506 : ordinaryPi (FullData.A.row (141506 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 573379) := ⟨Elkies28.K28Q074.datum014.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141506 : Fin 149155) 573379
    Elkies28.K28Q074.datum014.translatedRoot Elkies28.K28Q074.datum015.translatedRoot Elkies28.K28Q074.datum016.translatedRoot
    Elkies28.K28Q074.datum014.exponent Elkies28.K28Q074.datum015.exponent Elkies28.K28Q074.datum016.exponent
    Elkies28.K28Q074.datum014.root Elkies28.K28Q074.datum015.root Elkies28.K28Q074.datum016.root
    47031 47032 47033
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum014 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum014 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum014 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47031, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum015 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum015 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum015 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47032, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum016 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum016 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum016 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47033, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141506) =
      [(47031, 2), (47032, 2), (47033, 2)])

/-- Fully split scalar CSR row 141507, above 573383. -/
theorem row_141507 : ordinaryPi (FullData.A.row (141507 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 573383) := ⟨Elkies28.K28Q074.datum017.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141507 : Fin 149155) 573383
    Elkies28.K28Q074.datum017.translatedRoot Elkies28.K28Q074.datum018.translatedRoot Elkies28.K28Q074.datum019.translatedRoot
    Elkies28.K28Q074.datum017.exponent Elkies28.K28Q074.datum018.exponent Elkies28.K28Q074.datum019.exponent
    Elkies28.K28Q074.datum017.root Elkies28.K28Q074.datum018.root Elkies28.K28Q074.datum019.root
    47034 47035 47036
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum017 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum017 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum017 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47034, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum018 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum018 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum018 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47035, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum019 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum019 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum019 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47036, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141507) =
      [(47034, 2), (47035, 2), (47036, 2)])

/-- Fully split scalar CSR row 141508, above 573673. -/
theorem row_141508 : ordinaryPi (FullData.A.row (141508 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 573673) := ⟨Elkies28.K28Q074.datum031.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141508 : Fin 149155) 573673
    Elkies28.K28Q074.datum031.translatedRoot Elkies28.K28Q074.datum032.translatedRoot Elkies28.K28Q074.datum033.translatedRoot
    Elkies28.K28Q074.datum031.exponent Elkies28.K28Q074.datum032.exponent Elkies28.K28Q074.datum033.exponent
    Elkies28.K28Q074.datum031.root Elkies28.K28Q074.datum032.root Elkies28.K28Q074.datum033.root
    47048 47049 47050
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum031 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum031 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum031 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47048, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum032 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum032 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum032 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47049, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum033 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum033 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum033 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47050, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141508) =
      [(47048, 2), (47049, 2), (47050, 2)])

/-- Fully split scalar CSR row 141509, above 573787. -/
theorem row_141509 : ordinaryPi (FullData.A.row (141509 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 573787) := ⟨Elkies28.K28Q074.datum040.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141509 : Fin 149155) 573787
    Elkies28.K28Q074.datum040.translatedRoot Elkies28.K28Q074.datum041.translatedRoot Elkies28.K28Q074.datum042.translatedRoot
    Elkies28.K28Q074.datum040.exponent Elkies28.K28Q074.datum041.exponent Elkies28.K28Q074.datum042.exponent
    Elkies28.K28Q074.datum040.root Elkies28.K28Q074.datum041.root Elkies28.K28Q074.datum042.root
    47057 47058 47059
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum040 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum040 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum040 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47057, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum041 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum041 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum041 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47058, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum042 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum042 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum042 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47059, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141509) =
      [(47057, 2), (47058, 2), (47059, 2)])

/-- Fully split scalar CSR row 141510, above 573929. -/
theorem row_141510 : ordinaryPi (FullData.A.row (141510 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 573929) := ⟨Elkies28.K28Q074.datum051.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141510 : Fin 149155) 573929
    Elkies28.K28Q074.datum051.translatedRoot Elkies28.K28Q074.datum052.translatedRoot Elkies28.K28Q074.datum053.translatedRoot
    Elkies28.K28Q074.datum051.exponent Elkies28.K28Q074.datum052.exponent Elkies28.K28Q074.datum053.exponent
    Elkies28.K28Q074.datum051.root Elkies28.K28Q074.datum052.root Elkies28.K28Q074.datum053.root
    47068 47069 47070
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum051 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum051 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum051 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47068, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum052 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum052 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum052 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47069, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum053 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum053 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum053 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47070, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141510) =
      [(47068, 2), (47069, 2), (47070, 2)])

/-- Fully split scalar CSR row 141511, above 573973. -/
theorem row_141511 : ordinaryPi (FullData.A.row (141511 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 573973) := ⟨Elkies28.K28Q074.datum057.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141511 : Fin 149155) 573973
    Elkies28.K28Q074.datum057.translatedRoot Elkies28.K28Q074.datum058.translatedRoot Elkies28.K28Q074.datum059.translatedRoot
    Elkies28.K28Q074.datum057.exponent Elkies28.K28Q074.datum058.exponent Elkies28.K28Q074.datum059.exponent
    Elkies28.K28Q074.datum057.root Elkies28.K28Q074.datum058.root Elkies28.K28Q074.datum059.root
    47074 47075 47076
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum057 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum057 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum057 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47074, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum058 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum058 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum058 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47075, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum059 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum059 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum059 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47076, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141511) =
      [(47074, 2), (47075, 2), (47076, 2)])

/-- Fully split scalar CSR row 141512, above 573977. -/
theorem row_141512 : ordinaryPi (FullData.A.row (141512 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 573977) := ⟨Elkies28.K28Q074.datum060.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141512 : Fin 149155) 573977
    Elkies28.K28Q074.datum060.translatedRoot Elkies28.K28Q074.datum061.translatedRoot Elkies28.K28Q074.datum062.translatedRoot
    Elkies28.K28Q074.datum060.exponent Elkies28.K28Q074.datum061.exponent Elkies28.K28Q074.datum062.exponent
    Elkies28.K28Q074.datum060.root Elkies28.K28Q074.datum061.root Elkies28.K28Q074.datum062.root
    47077 47078 47079
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum060 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum060 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum060 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47077, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum061 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum061 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum061 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47078, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum062 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum062 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum062 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47079, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141512) =
      [(47077, 2), (47078, 2), (47079, 2)])

/-- Fully split scalar CSR row 141513, above 574003. -/
theorem row_141513 : ordinaryPi (FullData.A.row (141513 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 574003) := ⟨Elkies28.K28Q074.datum063.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141513 : Fin 149155) 574003
    Elkies28.K28Q074.datum063.translatedRoot Elkies28.K28Q074.datum064.translatedRoot Elkies28.K28Q074.datum065.translatedRoot
    Elkies28.K28Q074.datum063.exponent Elkies28.K28Q074.datum064.exponent Elkies28.K28Q074.datum065.exponent
    Elkies28.K28Q074.datum063.root Elkies28.K28Q074.datum064.root Elkies28.K28Q074.datum065.root
    47080 47081 47082
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum063 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum063 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum063 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47080, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum064 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum064 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum064 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47081, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum065 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum065 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum065 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47082, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141513) =
      [(47080, 2), (47081, 2), (47082, 2)])

/-- Fully split scalar CSR row 141514, above 574031. -/
theorem row_141514 : ordinaryPi (FullData.A.row (141514 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 574031) := ⟨Elkies28.K28Q074.datum066.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141514 : Fin 149155) 574031
    Elkies28.K28Q074.datum066.translatedRoot Elkies28.K28Q074.datum067.translatedRoot Elkies28.K28Q074.datum068.translatedRoot
    Elkies28.K28Q074.datum066.exponent Elkies28.K28Q074.datum067.exponent Elkies28.K28Q074.datum068.exponent
    Elkies28.K28Q074.datum066.root Elkies28.K28Q074.datum067.root Elkies28.K28Q074.datum068.root
    47083 47084 47085
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum066 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum066 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum066 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47083, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum067 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum067 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum067 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47084, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum068 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum068 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum068 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47085, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141514) =
      [(47083, 2), (47084, 2), (47085, 2)])

/-- Fully split scalar CSR row 141515, above 574099. -/
theorem row_141515 : ordinaryPi (FullData.A.row (141515 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 574099) := ⟨Elkies28.K28Q074.datum071.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141515 : Fin 149155) 574099
    Elkies28.K28Q074.datum071.translatedRoot Elkies28.K28Q074.datum072.translatedRoot Elkies28.K28Q074.datum073.translatedRoot
    Elkies28.K28Q074.datum071.exponent Elkies28.K28Q074.datum072.exponent Elkies28.K28Q074.datum073.exponent
    Elkies28.K28Q074.datum071.root Elkies28.K28Q074.datum072.root Elkies28.K28Q074.datum073.root
    47088 47089 47090
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum071 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum071 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum071 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47088, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum072 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum072 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum072 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47089, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum073 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum073 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum073 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47090, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141515) =
      [(47088, 2), (47089, 2), (47090, 2)])

/-- Fully split scalar CSR row 141516, above 574159. -/
theorem row_141516 : ordinaryPi (FullData.A.row (141516 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 574159) := ⟨Elkies28.K28Q074.datum076.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141516 : Fin 149155) 574159
    Elkies28.K28Q074.datum076.translatedRoot Elkies28.K28Q074.datum077.translatedRoot Elkies28.K28Q074.datum078.translatedRoot
    Elkies28.K28Q074.datum076.exponent Elkies28.K28Q074.datum077.exponent Elkies28.K28Q074.datum078.exponent
    Elkies28.K28Q074.datum076.root Elkies28.K28Q074.datum077.root Elkies28.K28Q074.datum078.root
    47093 47094 47095
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum076 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum076 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum076 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47093, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum077 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum077 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum077 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47094, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum078 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum078 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum078 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47095, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141516) =
      [(47093, 2), (47094, 2), (47095, 2)])

/-- Fully split scalar CSR row 141517, above 574261. -/
theorem row_141517 : ordinaryPi (FullData.A.row (141517 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 574261) := ⟨Elkies28.K28Q074.datum083.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141517 : Fin 149155) 574261
    Elkies28.K28Q074.datum083.translatedRoot Elkies28.K28Q074.datum084.translatedRoot Elkies28.K28Q074.datum085.translatedRoot
    Elkies28.K28Q074.datum083.exponent Elkies28.K28Q074.datum084.exponent Elkies28.K28Q074.datum085.exponent
    Elkies28.K28Q074.datum083.root Elkies28.K28Q074.datum084.root Elkies28.K28Q074.datum085.root
    47100 47101 47102
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum083 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum083 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum083 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47100, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum084 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum084 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum084 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47101, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum085 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum085 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum085 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47102, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141517) =
      [(47100, 2), (47101, 2), (47102, 2)])

/-- Fully split scalar CSR row 141518, above 574279. -/
theorem row_141518 : ordinaryPi (FullData.A.row (141518 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 574279) := ⟨Elkies28.K28Q074.datum086.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141518 : Fin 149155) 574279
    Elkies28.K28Q074.datum086.translatedRoot Elkies28.K28Q074.datum087.translatedRoot Elkies28.K28Q074.datum088.translatedRoot
    Elkies28.K28Q074.datum086.exponent Elkies28.K28Q074.datum087.exponent Elkies28.K28Q074.datum088.exponent
    Elkies28.K28Q074.datum086.root Elkies28.K28Q074.datum087.root Elkies28.K28Q074.datum088.root
    47103 47104 47105
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum086 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum086 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum086 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47103, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum087 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum087 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum087 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47104, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum088 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum088 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum088 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47105, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141518) =
      [(47103, 2), (47104, 2), (47105, 2)])

/-- Fully split scalar CSR row 141519, above 574289. -/
theorem row_141519 : ordinaryPi (FullData.A.row (141519 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 574289) := ⟨Elkies28.K28Q074.datum090.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141519 : Fin 149155) 574289
    Elkies28.K28Q074.datum090.translatedRoot Elkies28.K28Q074.datum091.translatedRoot Elkies28.K28Q074.datum092.translatedRoot
    Elkies28.K28Q074.datum090.exponent Elkies28.K28Q074.datum091.exponent Elkies28.K28Q074.datum092.exponent
    Elkies28.K28Q074.datum090.root Elkies28.K28Q074.datum091.root Elkies28.K28Q074.datum092.root
    47107 47108 47109
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum090 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum090 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum090 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47107, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum091 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum091 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum091 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47108, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum092 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum092 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum092 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47109, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141519) =
      [(47107, 2), (47108, 2), (47109, 2)])

/-- Fully split scalar CSR row 141520, above 574297. -/
theorem row_141520 : ordinaryPi (FullData.A.row (141520 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 574297) := ⟨Elkies28.K28Q074.datum093.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141520 : Fin 149155) 574297
    Elkies28.K28Q074.datum093.translatedRoot Elkies28.K28Q074.datum094.translatedRoot Elkies28.K28Q074.datum095.translatedRoot
    Elkies28.K28Q074.datum093.exponent Elkies28.K28Q074.datum094.exponent Elkies28.K28Q074.datum095.exponent
    Elkies28.K28Q074.datum093.root Elkies28.K28Q074.datum094.root Elkies28.K28Q074.datum095.root
    47110 47111 47112
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum093 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum093 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum093 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum094 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum094 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum094 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47111, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum095 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum095 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum095 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47112, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141520) =
      [(47110, 2), (47111, 2), (47112, 2)])

/-- Fully split scalar CSR row 141521, above 574507. -/
theorem row_141521 : ordinaryPi (FullData.A.row (141521 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 574507) := ⟨Elkies28.K28Q074.datum105.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141521 : Fin 149155) 574507
    Elkies28.K28Q074.datum105.translatedRoot Elkies28.K28Q074.datum106.translatedRoot Elkies28.K28Q074.datum107.translatedRoot
    Elkies28.K28Q074.datum105.exponent Elkies28.K28Q074.datum106.exponent Elkies28.K28Q074.datum107.exponent
    Elkies28.K28Q074.datum105.root Elkies28.K28Q074.datum106.root Elkies28.K28Q074.datum107.root
    47122 47123 47124
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum105 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum105 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum105 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47122, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum106 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum106 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum106 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47123, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum107 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum107 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum107 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47124, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141521) =
      [(47122, 2), (47123, 2), (47124, 2)])

/-- Fully split scalar CSR row 141522, above 574657. -/
theorem row_141522 : ordinaryPi (FullData.A.row (141522 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 574657) := ⟨Elkies28.K28Q074.datum114.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141522 : Fin 149155) 574657
    Elkies28.K28Q074.datum114.translatedRoot Elkies28.K28Q074.datum115.translatedRoot Elkies28.K28Q074.datum116.translatedRoot
    Elkies28.K28Q074.datum114.exponent Elkies28.K28Q074.datum115.exponent Elkies28.K28Q074.datum116.exponent
    Elkies28.K28Q074.datum114.root Elkies28.K28Q074.datum115.root Elkies28.K28Q074.datum116.root
    47131 47132 47133
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum114 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum114 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum114 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47131, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum115 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum115 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum115 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47132, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum116 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum116 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum116 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47133, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141522) =
      [(47131, 2), (47132, 2), (47133, 2)])

/-- Fully split scalar CSR row 141523, above 574699. -/
theorem row_141523 : ordinaryPi (FullData.A.row (141523 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 574699) := ⟨Elkies28.K28Q074.datum119.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141523 : Fin 149155) 574699
    Elkies28.K28Q074.datum119.translatedRoot Elkies28.K28Q074.datum120.translatedRoot Elkies28.K28Q074.datum121.translatedRoot
    Elkies28.K28Q074.datum119.exponent Elkies28.K28Q074.datum120.exponent Elkies28.K28Q074.datum121.exponent
    Elkies28.K28Q074.datum119.root Elkies28.K28Q074.datum120.root Elkies28.K28Q074.datum121.root
    47136 47137 47138
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum119 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum119 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum119 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47136, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum120 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum120 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum120 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47137, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum121 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum121 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum121 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47138, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141523) =
      [(47136, 2), (47137, 2), (47138, 2)])

/-- Fully split scalar CSR row 141524, above 574789. -/
theorem row_141524 : ordinaryPi (FullData.A.row (141524 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 574789) := ⟨Elkies28.K28Q074.datum126.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141524 : Fin 149155) 574789
    Elkies28.K28Q074.datum126.translatedRoot Elkies28.K28Q074.datum127.translatedRoot Elkies28.K28Q074.datum128.translatedRoot
    Elkies28.K28Q074.datum126.exponent Elkies28.K28Q074.datum127.exponent Elkies28.K28Q074.datum128.exponent
    Elkies28.K28Q074.datum126.root Elkies28.K28Q074.datum127.root Elkies28.K28Q074.datum128.root
    47143 47144 47145
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum126 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum126 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum126 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47143, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum127 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum127 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum127 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47144, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum128 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum128 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum128 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47145, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141524) =
      [(47143, 2), (47144, 2), (47145, 2)])

/-- Fully split scalar CSR row 141525, above 574817. -/
theorem row_141525 : ordinaryPi (FullData.A.row (141525 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 574817) := ⟨Elkies28.K28Q074.datum130.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141525 : Fin 149155) 574817
    Elkies28.K28Q074.datum130.translatedRoot Elkies28.K28Q074.datum131.translatedRoot Elkies28.K28Q074.datum132.translatedRoot
    Elkies28.K28Q074.datum130.exponent Elkies28.K28Q074.datum131.exponent Elkies28.K28Q074.datum132.exponent
    Elkies28.K28Q074.datum130.root Elkies28.K28Q074.datum131.root Elkies28.K28Q074.datum132.root
    47147 47148 47149
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum130 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum130 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum130 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47147, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum131 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum131 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum131 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47148, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum132 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum132 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum132 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47149, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141525) =
      [(47147, 2), (47148, 2), (47149, 2)])

/-- Fully split scalar CSR row 141526, above 574907. -/
theorem row_141526 : ordinaryPi (FullData.A.row (141526 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 574907) := ⟨Elkies28.K28Q074.datum133.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141526 : Fin 149155) 574907
    Elkies28.K28Q074.datum133.translatedRoot Elkies28.K28Q074.datum134.translatedRoot Elkies28.K28Q074.datum135.translatedRoot
    Elkies28.K28Q074.datum133.exponent Elkies28.K28Q074.datum134.exponent Elkies28.K28Q074.datum135.exponent
    Elkies28.K28Q074.datum133.root Elkies28.K28Q074.datum134.root Elkies28.K28Q074.datum135.root
    47150 47151 47152
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum133 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum133 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum133 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47150, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum134 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum134 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum134 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47151, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum135 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum135 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum135 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47152, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141526) =
      [(47150, 2), (47151, 2), (47152, 2)])

/-- Fully split scalar CSR row 141527, above 574963. -/
theorem row_141527 : ordinaryPi (FullData.A.row (141527 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 574963) := ⟨Elkies28.K28Q074.datum140.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141527 : Fin 149155) 574963
    Elkies28.K28Q074.datum140.translatedRoot Elkies28.K28Q074.datum141.translatedRoot Elkies28.K28Q074.datum142.translatedRoot
    Elkies28.K28Q074.datum140.exponent Elkies28.K28Q074.datum141.exponent Elkies28.K28Q074.datum142.exponent
    Elkies28.K28Q074.datum140.root Elkies28.K28Q074.datum141.root Elkies28.K28Q074.datum142.root
    47157 47158 47159
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum140 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum140 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum140 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47157, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum141 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum141 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum141 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47158, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum142 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum142 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum142 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47159, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141527) =
      [(47157, 2), (47158, 2), (47159, 2)])

/-- Fully split scalar CSR row 141528, above 575053. -/
theorem row_141528 : ordinaryPi (FullData.A.row (141528 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 575053) := ⟨Elkies28.K28Q074.datum147.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141528 : Fin 149155) 575053
    Elkies28.K28Q074.datum147.translatedRoot Elkies28.K28Q074.datum148.translatedRoot Elkies28.K28Q074.datum149.translatedRoot
    Elkies28.K28Q074.datum147.exponent Elkies28.K28Q074.datum148.exponent Elkies28.K28Q074.datum149.exponent
    Elkies28.K28Q074.datum147.root Elkies28.K28Q074.datum148.root Elkies28.K28Q074.datum149.root
    47164 47165 47166
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum147 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum147 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum147 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47164, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum148 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum148 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum148 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47165, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum149 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum149 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum149 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47166, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141528) =
      [(47164, 2), (47165, 2), (47166, 2)])

/-- Fully split scalar CSR row 141529, above 575129. -/
theorem row_141529 : ordinaryPi (FullData.A.row (141529 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 575129) := ⟨Elkies28.K28Q074.datum153.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141529 : Fin 149155) 575129
    Elkies28.K28Q074.datum153.translatedRoot Elkies28.K28Q074.datum154.translatedRoot Elkies28.K28Q074.datum155.translatedRoot
    Elkies28.K28Q074.datum153.exponent Elkies28.K28Q074.datum154.exponent Elkies28.K28Q074.datum155.exponent
    Elkies28.K28Q074.datum153.root Elkies28.K28Q074.datum154.root Elkies28.K28Q074.datum155.root
    47170 47171 47172
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum153 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum153 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum153 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47170, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum154 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum154 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum154 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47171, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum155 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum155 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum155 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47172, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141529) =
      [(47170, 2), (47171, 2), (47172, 2)])

/-- Fully split scalar CSR row 141530, above 575173. -/
theorem row_141530 : ordinaryPi (FullData.A.row (141530 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 575173) := ⟨Elkies28.K28Q074.datum158.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141530 : Fin 149155) 575173
    Elkies28.K28Q074.datum158.translatedRoot Elkies28.K28Q074.datum159.translatedRoot Elkies28.K28Q074.datum160.translatedRoot
    Elkies28.K28Q074.datum158.exponent Elkies28.K28Q074.datum159.exponent Elkies28.K28Q074.datum160.exponent
    Elkies28.K28Q074.datum158.root Elkies28.K28Q074.datum159.root Elkies28.K28Q074.datum160.root
    47175 47176 47177
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum158 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum158 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum158 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47175, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum159 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum159 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum159 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47176, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum160 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum160 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum160 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47177, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141530) =
      [(47175, 2), (47176, 2), (47177, 2)])

/-- Fully split scalar CSR row 141531, above 575177. -/
theorem row_141531 : ordinaryPi (FullData.A.row (141531 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 575177) := ⟨Elkies28.K28Q074.datum161.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141531 : Fin 149155) 575177
    Elkies28.K28Q074.datum161.translatedRoot Elkies28.K28Q074.datum162.translatedRoot Elkies28.K28Q074.datum163.translatedRoot
    Elkies28.K28Q074.datum161.exponent Elkies28.K28Q074.datum162.exponent Elkies28.K28Q074.datum163.exponent
    Elkies28.K28Q074.datum161.root Elkies28.K28Q074.datum162.root Elkies28.K28Q074.datum163.root
    47178 47179 47180
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum161 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum161 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum161 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47178, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum162 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum162 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum162 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47179, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum163 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum163 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum163 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47180, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141531) =
      [(47178, 2), (47179, 2), (47180, 2)])

/-- Fully split scalar CSR row 141532, above 575257. -/
theorem row_141532 : ordinaryPi (FullData.A.row (141532 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 575257) := ⟨Elkies28.K28Q074.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141532 : Fin 149155) 575257
    Elkies28.K28Q074.datum168.translatedRoot Elkies28.K28Q074.datum169.translatedRoot Elkies28.K28Q074.datum170.translatedRoot
    Elkies28.K28Q074.datum168.exponent Elkies28.K28Q074.datum169.exponent Elkies28.K28Q074.datum170.exponent
    Elkies28.K28Q074.datum168.root Elkies28.K28Q074.datum169.root Elkies28.K28Q074.datum170.root
    47185 47186 47187
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum168 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum168 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum168 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47185, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum169 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum169 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum169 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47186, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum170 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum170 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum170 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47187, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141532) =
      [(47185, 2), (47186, 2), (47187, 2)])

/-- Fully split scalar CSR row 141533, above 575513. -/
theorem row_141533 : ordinaryPi (FullData.A.row (141533 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 575513) := ⟨Elkies28.K28Q074.datum178.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141533 : Fin 149155) 575513
    Elkies28.K28Q074.datum178.translatedRoot Elkies28.K28Q074.datum179.translatedRoot Elkies28.K28Q074.datum180.translatedRoot
    Elkies28.K28Q074.datum178.exponent Elkies28.K28Q074.datum179.exponent Elkies28.K28Q074.datum180.exponent
    Elkies28.K28Q074.datum178.root Elkies28.K28Q074.datum179.root Elkies28.K28Q074.datum180.root
    47195 47196 47197
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum178 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum178 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum178 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47195, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum179 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum179 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum179 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum180 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum180 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum180 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47197, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141533) =
      [(47195, 2), (47196, 2), (47197, 2)])

/-- Fully split scalar CSR row 141534, above 575573. -/
theorem row_141534 : ordinaryPi (FullData.A.row (141534 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 575573) := ⟨Elkies28.K28Q074.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141534 : Fin 149155) 575573
    Elkies28.K28Q074.datum181.translatedRoot Elkies28.K28Q074.datum182.translatedRoot Elkies28.K28Q074.datum183.translatedRoot
    Elkies28.K28Q074.datum181.exponent Elkies28.K28Q074.datum182.exponent Elkies28.K28Q074.datum183.exponent
    Elkies28.K28Q074.datum181.root Elkies28.K28Q074.datum182.root Elkies28.K28Q074.datum183.root
    47198 47199 47200
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum181 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum181 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum181 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47198, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum182 ∈ Elkies28.K28C235.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum182 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum182 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47199, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum183 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum183 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum183 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47200, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141534) =
      [(47198, 2), (47199, 2), (47200, 2)])

/-- Fully split scalar CSR row 141535, above 575623. -/
theorem row_141535 : ordinaryPi (FullData.A.row (141535 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 575623) := ⟨Elkies28.K28Q074.datum188.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141535 : Fin 149155) 575623
    Elkies28.K28Q074.datum188.translatedRoot Elkies28.K28Q074.datum189.translatedRoot Elkies28.K28Q074.datum190.translatedRoot
    Elkies28.K28Q074.datum188.exponent Elkies28.K28Q074.datum189.exponent Elkies28.K28Q074.datum190.exponent
    Elkies28.K28Q074.datum188.root Elkies28.K28Q074.datum189.root Elkies28.K28Q074.datum190.root
    47205 47206 47207
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum188 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum188 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum188 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47205, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum189 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum189 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum189 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47206, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum190 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum190 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum190 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47207, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141535) =
      [(47205, 2), (47206, 2), (47207, 2)])

/-- Fully split scalar CSR row 141536, above 575647. -/
theorem row_141536 : ordinaryPi (FullData.A.row (141536 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 575647) := ⟨Elkies28.K28Q074.datum191.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141536 : Fin 149155) 575647
    Elkies28.K28Q074.datum191.translatedRoot Elkies28.K28Q074.datum192.translatedRoot Elkies28.K28Q074.datum193.translatedRoot
    Elkies28.K28Q074.datum191.exponent Elkies28.K28Q074.datum192.exponent Elkies28.K28Q074.datum193.exponent
    Elkies28.K28Q074.datum191.root Elkies28.K28Q074.datum192.root Elkies28.K28Q074.datum193.root
    47208 47209 47210
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum191 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum191 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum191 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47208, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum192 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum192 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum192 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47209, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum193 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum193 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum193 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47210, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141536) =
      [(47208, 2), (47209, 2), (47210, 2)])

/-- Fully split scalar CSR row 141537, above 575651. -/
theorem row_141537 : ordinaryPi (FullData.A.row (141537 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 575651) := ⟨Elkies28.K28Q074.datum194.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141537 : Fin 149155) 575651
    Elkies28.K28Q074.datum194.translatedRoot Elkies28.K28Q074.datum195.translatedRoot Elkies28.K28Q074.datum196.translatedRoot
    Elkies28.K28Q074.datum194.exponent Elkies28.K28Q074.datum195.exponent Elkies28.K28Q074.datum196.exponent
    Elkies28.K28Q074.datum194.root Elkies28.K28Q074.datum195.root Elkies28.K28Q074.datum196.root
    47211 47212 47213
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum194 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum194 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum194 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47211, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum195 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum195 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum195 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47212, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum196 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum196 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum196 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47213, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141537) =
      [(47211, 2), (47212, 2), (47213, 2)])

/-- Fully split scalar CSR row 141538, above 575669. -/
theorem row_141538 : ordinaryPi (FullData.A.row (141538 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 575669) := ⟨Elkies28.K28Q074.datum197.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141538 : Fin 149155) 575669
    Elkies28.K28Q074.datum197.translatedRoot Elkies28.K28Q074.datum198.translatedRoot Elkies28.K28Q074.datum199.translatedRoot
    Elkies28.K28Q074.datum197.exponent Elkies28.K28Q074.datum198.exponent Elkies28.K28Q074.datum199.exponent
    Elkies28.K28Q074.datum197.root Elkies28.K28Q074.datum198.root Elkies28.K28Q074.datum199.root
    47214 47215 47216
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum197 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum197 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum197 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum198 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum198 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum198 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47215, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum199 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum199 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum199 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47216, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141538) =
      [(47214, 2), (47215, 2), (47216, 2)])

/-- Fully split scalar CSR row 141539, above 575699. -/
theorem row_141539 : ordinaryPi (FullData.A.row (141539 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 575699) := ⟨Elkies28.K28Q074.datum202.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141539 : Fin 149155) 575699
    Elkies28.K28Q074.datum202.translatedRoot Elkies28.K28Q074.datum203.translatedRoot Elkies28.K28Q074.datum204.translatedRoot
    Elkies28.K28Q074.datum202.exponent Elkies28.K28Q074.datum203.exponent Elkies28.K28Q074.datum204.exponent
    Elkies28.K28Q074.datum202.root Elkies28.K28Q074.datum203.root Elkies28.K28Q074.datum204.root
    47219 47220 47221
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum202 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum202 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum202 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47219, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum203 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum203 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum203 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47220, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum204 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum204 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum204 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47221, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141539) =
      [(47219, 2), (47220, 2), (47221, 2)])

/-- Fully split scalar CSR row 141540, above 575747. -/
theorem row_141540 : ordinaryPi (FullData.A.row (141540 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 575747) := ⟨Elkies28.K28Q074.datum206.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141540 : Fin 149155) 575747
    Elkies28.K28Q074.datum206.translatedRoot Elkies28.K28Q074.datum207.translatedRoot Elkies28.K28Q074.datum208.translatedRoot
    Elkies28.K28Q074.datum206.exponent Elkies28.K28Q074.datum207.exponent Elkies28.K28Q074.datum208.exponent
    Elkies28.K28Q074.datum206.root Elkies28.K28Q074.datum207.root Elkies28.K28Q074.datum208.root
    47223 47224 47225
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum206 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum206 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum206 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47223, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum207 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum207 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum207 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47224, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum208 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum208 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum208 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47225, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141540) =
      [(47223, 2), (47224, 2), (47225, 2)])

/-- Fully split scalar CSR row 141541, above 575821. -/
theorem row_141541 : ordinaryPi (FullData.A.row (141541 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 575821) := ⟨Elkies28.K28Q074.datum212.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141541 : Fin 149155) 575821
    Elkies28.K28Q074.datum212.translatedRoot Elkies28.K28Q074.datum213.translatedRoot Elkies28.K28Q074.datum214.translatedRoot
    Elkies28.K28Q074.datum212.exponent Elkies28.K28Q074.datum213.exponent Elkies28.K28Q074.datum214.exponent
    Elkies28.K28Q074.datum212.root Elkies28.K28Q074.datum213.root Elkies28.K28Q074.datum214.root
    47229 47230 47231
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum212 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum212 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum212 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47229, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum213 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum213 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum213 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47230, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum214 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum214 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum214 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47231, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141541) =
      [(47229, 2), (47230, 2), (47231, 2)])

/-- Fully split scalar CSR row 141542, above 575837. -/
theorem row_141542 : ordinaryPi (FullData.A.row (141542 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 575837) := ⟨Elkies28.K28Q074.datum215.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141542 : Fin 149155) 575837
    Elkies28.K28Q074.datum215.translatedRoot Elkies28.K28Q074.datum216.translatedRoot Elkies28.K28Q074.datum217.translatedRoot
    Elkies28.K28Q074.datum215.exponent Elkies28.K28Q074.datum216.exponent Elkies28.K28Q074.datum217.exponent
    Elkies28.K28Q074.datum215.root Elkies28.K28Q074.datum216.root Elkies28.K28Q074.datum217.root
    47232 47233 47234
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum215 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum215 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum215 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47232, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum216 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum216 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum216 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47233, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum217 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum217 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum217 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47234, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141542) =
      [(47232, 2), (47233, 2), (47234, 2)])

/-- Fully split scalar CSR row 141543, above 575867. -/
theorem row_141543 : ordinaryPi (FullData.A.row (141543 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 575867) := ⟨Elkies28.K28Q074.datum220.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141543 : Fin 149155) 575867
    Elkies28.K28Q074.datum220.translatedRoot Elkies28.K28Q074.datum221.translatedRoot Elkies28.K28Q074.datum222.translatedRoot
    Elkies28.K28Q074.datum220.exponent Elkies28.K28Q074.datum221.exponent Elkies28.K28Q074.datum222.exponent
    Elkies28.K28Q074.datum220.root Elkies28.K28Q074.datum221.root Elkies28.K28Q074.datum222.root
    47237 47238 47239
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum220 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum220 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum220 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47237, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum221 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum221 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum221 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47238, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum222 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum222 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum222 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47239, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141543) =
      [(47237, 2), (47238, 2), (47239, 2)])

/-- Fully split scalar CSR row 141544, above 575903. -/
theorem row_141544 : ordinaryPi (FullData.A.row (141544 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 575903) := ⟨Elkies28.K28Q074.datum224.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141544 : Fin 149155) 575903
    Elkies28.K28Q074.datum224.translatedRoot Elkies28.K28Q074.datum225.translatedRoot Elkies28.K28Q074.datum226.translatedRoot
    Elkies28.K28Q074.datum224.exponent Elkies28.K28Q074.datum225.exponent Elkies28.K28Q074.datum226.exponent
    Elkies28.K28Q074.datum224.root Elkies28.K28Q074.datum225.root Elkies28.K28Q074.datum226.root
    47241 47242 47243
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum224 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum224 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum224 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47241, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum225 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum225 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum225 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47242, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum226 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum226 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum226 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47243, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141544) =
      [(47241, 2), (47242, 2), (47243, 2)])

/-- Fully split scalar CSR row 141545, above 575987. -/
theorem row_141545 : ordinaryPi (FullData.A.row (141545 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 575987) := ⟨Elkies28.K28Q074.datum231.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141545 : Fin 149155) 575987
    Elkies28.K28Q074.datum231.translatedRoot Elkies28.K28Q074.datum232.translatedRoot Elkies28.K28Q074.datum233.translatedRoot
    Elkies28.K28Q074.datum231.exponent Elkies28.K28Q074.datum232.exponent Elkies28.K28Q074.datum233.exponent
    Elkies28.K28Q074.datum231.root Elkies28.K28Q074.datum232.root Elkies28.K28Q074.datum233.root
    47248 47249 47250
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum231 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum231 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum231 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47248, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum232 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum232 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum232 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47249, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum233 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum233 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum233 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47250, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141545) =
      [(47248, 2), (47249, 2), (47250, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
