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
/-- Fully split scalar CSR row 147946, above 1097461. -/
theorem row_147946 : ordinaryPi (FullData.A.row (147946 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1097461) := ⟨Elkies28.K28Z038.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147946 : Fin 149155) 1097461
    Elkies28.K28Z038.datum103.translatedRoot Elkies28.K28Z038.datum104.translatedRoot Elkies28.K28Z038.datum105.translatedRoot
    Elkies28.K28Z038.datum103.exponent Elkies28.K28Z038.datum104.exponent Elkies28.K28Z038.datum105.exponent
    Elkies28.K28Z038.datum103.root Elkies28.K28Z038.datum104.root Elkies28.K28Z038.datum105.root
    85520 85521 85522
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum103 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum103 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum103 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85520, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum104 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum104 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum104 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85521, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum105 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum105 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum105 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85522, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147946) =
      [(85520, 2), (85521, 2), (85522, 2)])

/-- Fully split scalar CSR row 147947, above 1097543. -/
theorem row_147947 : ordinaryPi (FullData.A.row (147947 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1097543) := ⟨Elkies28.K28Z038.datum109.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147947 : Fin 149155) 1097543
    Elkies28.K28Z038.datum109.translatedRoot Elkies28.K28Z038.datum110.translatedRoot Elkies28.K28Z038.datum111.translatedRoot
    Elkies28.K28Z038.datum109.exponent Elkies28.K28Z038.datum110.exponent Elkies28.K28Z038.datum111.exponent
    Elkies28.K28Z038.datum109.root Elkies28.K28Z038.datum110.root Elkies28.K28Z038.datum111.root
    85526 85527 85528
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum109 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum109 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum109 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85526, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum110 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum110 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum110 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85527, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum111 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum111 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum111 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85528, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147947) =
      [(85526, 2), (85527, 2), (85528, 2)])

/-- Fully split scalar CSR row 147948, above 1097627. -/
theorem row_147948 : ordinaryPi (FullData.A.row (147948 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1097627) := ⟨Elkies28.K28Z038.datum114.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147948 : Fin 149155) 1097627
    Elkies28.K28Z038.datum114.translatedRoot Elkies28.K28Z038.datum115.translatedRoot Elkies28.K28Z038.datum116.translatedRoot
    Elkies28.K28Z038.datum114.exponent Elkies28.K28Z038.datum115.exponent Elkies28.K28Z038.datum116.exponent
    Elkies28.K28Z038.datum114.root Elkies28.K28Z038.datum115.root Elkies28.K28Z038.datum116.root
    85531 85532 85533
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum114 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum114 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum114 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85531, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum115 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum115 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum115 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85532, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum116 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum116 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum116 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85533, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147948) =
      [(85531, 2), (85532, 2), (85533, 2)])

/-- Fully split scalar CSR row 147949, above 1097699. -/
theorem row_147949 : ordinaryPi (FullData.A.row (147949 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1097699) := ⟨Elkies28.K28Z038.datum119.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147949 : Fin 149155) 1097699
    Elkies28.K28Z038.datum119.translatedRoot Elkies28.K28Z038.datum120.translatedRoot Elkies28.K28Z038.datum121.translatedRoot
    Elkies28.K28Z038.datum119.exponent Elkies28.K28Z038.datum120.exponent Elkies28.K28Z038.datum121.exponent
    Elkies28.K28Z038.datum119.root Elkies28.K28Z038.datum120.root Elkies28.K28Z038.datum121.root
    85536 85537 85538
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum119 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum119 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum119 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85536, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum120 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum120 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum120 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85537, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum121 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum121 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum121 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85538, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147949) =
      [(85536, 2), (85537, 2), (85538, 2)])

/-- Fully split scalar CSR row 147950, above 1097729. -/
theorem row_147950 : ordinaryPi (FullData.A.row (147950 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1097729) := ⟨Elkies28.K28Z038.datum123.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147950 : Fin 149155) 1097729
    Elkies28.K28Z038.datum123.translatedRoot Elkies28.K28Z038.datum124.translatedRoot Elkies28.K28Z038.datum125.translatedRoot
    Elkies28.K28Z038.datum123.exponent Elkies28.K28Z038.datum124.exponent Elkies28.K28Z038.datum125.exponent
    Elkies28.K28Z038.datum123.root Elkies28.K28Z038.datum124.root Elkies28.K28Z038.datum125.root
    85540 85541 85542
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum123 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum123 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum123 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85540, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum124 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum124 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum124 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85541, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum125 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum125 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum125 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85542, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147950) =
      [(85540, 2), (85541, 2), (85542, 2)])

/-- Fully split scalar CSR row 147951, above 1097849. -/
theorem row_147951 : ordinaryPi (FullData.A.row (147951 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1097849) := ⟨Elkies28.K28Z038.datum127.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147951 : Fin 149155) 1097849
    Elkies28.K28Z038.datum127.translatedRoot Elkies28.K28Z038.datum128.translatedRoot Elkies28.K28Z038.datum129.translatedRoot
    Elkies28.K28Z038.datum127.exponent Elkies28.K28Z038.datum128.exponent Elkies28.K28Z038.datum129.exponent
    Elkies28.K28Z038.datum127.root Elkies28.K28Z038.datum128.root Elkies28.K28Z038.datum129.root
    85544 85545 85546
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum127 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum127 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum127 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85544, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum128 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum128 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum128 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85545, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum129 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum129 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum129 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85546, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147951) =
      [(85544, 2), (85545, 2), (85546, 2)])

/-- Fully split scalar CSR row 147952, above 1098121. -/
theorem row_147952 : ordinaryPi (FullData.A.row (147952 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1098121) := ⟨Elkies28.K28Z038.datum145.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147952 : Fin 149155) 1098121
    Elkies28.K28Z038.datum145.translatedRoot Elkies28.K28Z038.datum146.translatedRoot Elkies28.K28Z038.datum147.translatedRoot
    Elkies28.K28Z038.datum145.exponent Elkies28.K28Z038.datum146.exponent Elkies28.K28Z038.datum147.exponent
    Elkies28.K28Z038.datum145.root Elkies28.K28Z038.datum146.root Elkies28.K28Z038.datum147.root
    85562 85563 85564
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum145 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum145 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum145 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85562, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum146 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum146 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum146 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85563, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum147 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum147 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum147 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85564, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147952) =
      [(85562, 2), (85563, 2), (85564, 2)])

/-- Fully split scalar CSR row 147953, above 1098187. -/
theorem row_147953 : ordinaryPi (FullData.A.row (147953 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1098187) := ⟨Elkies28.K28Z038.datum150.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147953 : Fin 149155) 1098187
    Elkies28.K28Z038.datum150.translatedRoot Elkies28.K28Z038.datum151.translatedRoot Elkies28.K28Z038.datum152.translatedRoot
    Elkies28.K28Z038.datum150.exponent Elkies28.K28Z038.datum151.exponent Elkies28.K28Z038.datum152.exponent
    Elkies28.K28Z038.datum150.root Elkies28.K28Z038.datum151.root Elkies28.K28Z038.datum152.root
    85567 85568 85569
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum150 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum150 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum150 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85567, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum151 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum151 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum151 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85568, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum152 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum152 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum152 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85569, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147953) =
      [(85567, 2), (85568, 2), (85569, 2)])

/-- Fully split scalar CSR row 147954, above 1098191. -/
theorem row_147954 : ordinaryPi (FullData.A.row (147954 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1098191) := ⟨Elkies28.K28Z038.datum153.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147954 : Fin 149155) 1098191
    Elkies28.K28Z038.datum153.translatedRoot Elkies28.K28Z038.datum154.translatedRoot Elkies28.K28Z038.datum155.translatedRoot
    Elkies28.K28Z038.datum153.exponent Elkies28.K28Z038.datum154.exponent Elkies28.K28Z038.datum155.exponent
    Elkies28.K28Z038.datum153.root Elkies28.K28Z038.datum154.root Elkies28.K28Z038.datum155.root
    85570 85571 85572
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum153 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum153 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum153 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85570, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum154 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum154 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum154 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85571, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum155 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum155 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum155 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85572, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147954) =
      [(85570, 2), (85571, 2), (85572, 2)])

/-- Fully split scalar CSR row 147955, above 1098269. -/
theorem row_147955 : ordinaryPi (FullData.A.row (147955 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1098269) := ⟨Elkies28.K28Z038.datum160.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147955 : Fin 149155) 1098269
    Elkies28.K28Z038.datum160.translatedRoot Elkies28.K28Z038.datum161.translatedRoot Elkies28.K28Z038.datum162.translatedRoot
    Elkies28.K28Z038.datum160.exponent Elkies28.K28Z038.datum161.exponent Elkies28.K28Z038.datum162.exponent
    Elkies28.K28Z038.datum160.root Elkies28.K28Z038.datum161.root Elkies28.K28Z038.datum162.root
    85577 85578 85579
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum160 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum160 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum160 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85577, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum161 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum161 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum161 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85578, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum162 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum162 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum162 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85579, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147955) =
      [(85577, 2), (85578, 2), (85579, 2)])

/-- Fully split scalar CSR row 147956, above 1098287. -/
theorem row_147956 : ordinaryPi (FullData.A.row (147956 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1098287) := ⟨Elkies28.K28Z038.datum163.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147956 : Fin 149155) 1098287
    Elkies28.K28Z038.datum163.translatedRoot Elkies28.K28Z038.datum164.translatedRoot Elkies28.K28Z038.datum165.translatedRoot
    Elkies28.K28Z038.datum163.exponent Elkies28.K28Z038.datum164.exponent Elkies28.K28Z038.datum165.exponent
    Elkies28.K28Z038.datum163.root Elkies28.K28Z038.datum164.root Elkies28.K28Z038.datum165.root
    85580 85581 85582
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum163 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum163 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum163 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85580, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum164 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum164 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum164 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85581, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum165 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum165 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum165 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85582, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147956) =
      [(85580, 2), (85581, 2), (85582, 2)])

/-- Fully split scalar CSR row 147957, above 1098311. -/
theorem row_147957 : ordinaryPi (FullData.A.row (147957 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1098311) := ⟨Elkies28.K28Z038.datum166.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147957 : Fin 149155) 1098311
    Elkies28.K28Z038.datum166.translatedRoot Elkies28.K28Z038.datum167.translatedRoot Elkies28.K28Z038.datum168.translatedRoot
    Elkies28.K28Z038.datum166.exponent Elkies28.K28Z038.datum167.exponent Elkies28.K28Z038.datum168.exponent
    Elkies28.K28Z038.datum166.root Elkies28.K28Z038.datum167.root Elkies28.K28Z038.datum168.root
    85583 85584 85585
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum166 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum166 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum166 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85583, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum167 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum167 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum167 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85584, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum168 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum168 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum168 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85585, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147957) =
      [(85583, 2), (85584, 2), (85585, 2)])

/-- Fully split scalar CSR row 147958, above 1098313. -/
theorem row_147958 : ordinaryPi (FullData.A.row (147958 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1098313) := ⟨Elkies28.K28Z038.datum169.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147958 : Fin 149155) 1098313
    Elkies28.K28Z038.datum169.translatedRoot Elkies28.K28Z038.datum170.translatedRoot Elkies28.K28Z038.datum171.translatedRoot
    Elkies28.K28Z038.datum169.exponent Elkies28.K28Z038.datum170.exponent Elkies28.K28Z038.datum171.exponent
    Elkies28.K28Z038.datum169.root Elkies28.K28Z038.datum170.root Elkies28.K28Z038.datum171.root
    85586 85587 85588
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum169 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum169 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum169 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85586, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum170 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum170 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum170 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85587, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum171 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum171 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum171 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85588, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147958) =
      [(85586, 2), (85587, 2), (85588, 2)])

/-- Fully split scalar CSR row 147959, above 1098379. -/
theorem row_147959 : ordinaryPi (FullData.A.row (147959 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1098379) := ⟨Elkies28.K28Z038.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147959 : Fin 149155) 1098379
    Elkies28.K28Z038.datum173.translatedRoot Elkies28.K28Z038.datum174.translatedRoot Elkies28.K28Z038.datum175.translatedRoot
    Elkies28.K28Z038.datum173.exponent Elkies28.K28Z038.datum174.exponent Elkies28.K28Z038.datum175.exponent
    Elkies28.K28Z038.datum173.root Elkies28.K28Z038.datum174.root Elkies28.K28Z038.datum175.root
    85590 85591 85592
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum173 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum173 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum173 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85590, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum174 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum174 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum174 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85591, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum175 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum175 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum175 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85592, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147959) =
      [(85590, 2), (85591, 2), (85592, 2)])

/-- Fully split scalar CSR row 147960, above 1098479. -/
theorem row_147960 : ordinaryPi (FullData.A.row (147960 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1098479) := ⟨Elkies28.K28Z038.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147960 : Fin 149155) 1098479
    Elkies28.K28Z038.datum181.translatedRoot Elkies28.K28Z038.datum182.translatedRoot Elkies28.K28Z038.datum183.translatedRoot
    Elkies28.K28Z038.datum181.exponent Elkies28.K28Z038.datum182.exponent Elkies28.K28Z038.datum183.exponent
    Elkies28.K28Z038.datum181.root Elkies28.K28Z038.datum182.root Elkies28.K28Z038.datum183.root
    85598 85599 85600
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum181 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum181 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum181 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85598, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum182 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum182 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum182 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85599, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum183 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum183 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum183 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85600, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147960) =
      [(85598, 2), (85599, 2), (85600, 2)])

/-- Fully split scalar CSR row 147961, above 1098533. -/
theorem row_147961 : ordinaryPi (FullData.A.row (147961 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1098533) := ⟨Elkies28.K28Z038.datum187.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147961 : Fin 149155) 1098533
    Elkies28.K28Z038.datum187.translatedRoot Elkies28.K28Z038.datum188.translatedRoot Elkies28.K28Z038.datum189.translatedRoot
    Elkies28.K28Z038.datum187.exponent Elkies28.K28Z038.datum188.exponent Elkies28.K28Z038.datum189.exponent
    Elkies28.K28Z038.datum187.root Elkies28.K28Z038.datum188.root Elkies28.K28Z038.datum189.root
    85604 85605 85606
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum187 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum187 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum187 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85604, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum188 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum188 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum188 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum189 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum189 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum189 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85606, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147961) =
      [(85604, 2), (85605, 2), (85606, 2)])

/-- Fully split scalar CSR row 147962, above 1098673. -/
theorem row_147962 : ordinaryPi (FullData.A.row (147962 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1098673) := ⟨Elkies28.K28Z038.datum194.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147962 : Fin 149155) 1098673
    Elkies28.K28Z038.datum194.translatedRoot Elkies28.K28Z038.datum195.translatedRoot Elkies28.K28Z038.datum196.translatedRoot
    Elkies28.K28Z038.datum194.exponent Elkies28.K28Z038.datum195.exponent Elkies28.K28Z038.datum196.exponent
    Elkies28.K28Z038.datum194.root Elkies28.K28Z038.datum195.root Elkies28.K28Z038.datum196.root
    85611 85612 85613
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum194 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum194 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum194 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85611, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum195 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum195 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum195 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85612, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum196 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum196 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum196 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85613, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147962) =
      [(85611, 2), (85612, 2), (85613, 2)])

/-- Fully split scalar CSR row 147963, above 1099223. -/
theorem row_147963 : ordinaryPi (FullData.A.row (147963 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1099223) := ⟨Elkies28.K28Z038.datum218.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147963 : Fin 149155) 1099223
    Elkies28.K28Z038.datum218.translatedRoot Elkies28.K28Z038.datum219.translatedRoot Elkies28.K28Z038.datum220.translatedRoot
    Elkies28.K28Z038.datum218.exponent Elkies28.K28Z038.datum219.exponent Elkies28.K28Z038.datum220.exponent
    Elkies28.K28Z038.datum218.root Elkies28.K28Z038.datum219.root Elkies28.K28Z038.datum220.root
    85635 85636 85637
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum218 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum218 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum218 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85635, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum219 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum219 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum219 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85636, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum220 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum220 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum220 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85637, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147963) =
      [(85635, 2), (85636, 2), (85637, 2)])

/-- Fully split scalar CSR row 147964, above 1099261. -/
theorem row_147964 : ordinaryPi (FullData.A.row (147964 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1099261) := ⟨Elkies28.K28Z038.datum223.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147964 : Fin 149155) 1099261
    Elkies28.K28Z038.datum223.translatedRoot Elkies28.K28Z038.datum224.translatedRoot Elkies28.K28Z038.datum225.translatedRoot
    Elkies28.K28Z038.datum223.exponent Elkies28.K28Z038.datum224.exponent Elkies28.K28Z038.datum225.exponent
    Elkies28.K28Z038.datum223.root Elkies28.K28Z038.datum224.root Elkies28.K28Z038.datum225.root
    85640 85641 85642
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum223 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum223 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum223 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85640, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum224 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum224 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum224 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85641, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum225 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum225 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum225 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85642, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147964) =
      [(85640, 2), (85641, 2), (85642, 2)])

/-- Fully split scalar CSR row 147965, above 1099279. -/
theorem row_147965 : ordinaryPi (FullData.A.row (147965 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1099279) := ⟨Elkies28.K28Z038.datum226.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147965 : Fin 149155) 1099279
    Elkies28.K28Z038.datum226.translatedRoot Elkies28.K28Z038.datum227.translatedRoot Elkies28.K28Z038.datum228.translatedRoot
    Elkies28.K28Z038.datum226.exponent Elkies28.K28Z038.datum227.exponent Elkies28.K28Z038.datum228.exponent
    Elkies28.K28Z038.datum226.root Elkies28.K28Z038.datum227.root Elkies28.K28Z038.datum228.root
    85643 85644 85645
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum226 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum226 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum226 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85643, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum227 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum227 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum227 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85644, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum228 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum228 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum228 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85645, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147965) =
      [(85643, 2), (85644, 2), (85645, 2)])

/-- Fully split scalar CSR row 147966, above 1099313. -/
theorem row_147966 : ordinaryPi (FullData.A.row (147966 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1099313) := ⟨Elkies28.K28Z038.datum231.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147966 : Fin 149155) 1099313
    Elkies28.K28Z038.datum231.translatedRoot Elkies28.K28Z038.datum232.translatedRoot Elkies28.K28Z038.datum233.translatedRoot
    Elkies28.K28Z038.datum231.exponent Elkies28.K28Z038.datum232.exponent Elkies28.K28Z038.datum233.exponent
    Elkies28.K28Z038.datum231.root Elkies28.K28Z038.datum232.root Elkies28.K28Z038.datum233.root
    85648 85649 85650
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum231 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum231 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum231 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85648, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum232 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum232 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum232 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85649, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum233 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum233 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum233 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85650, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147966) =
      [(85648, 2), (85649, 2), (85650, 2)])

/-- Fully split scalar CSR row 147967, above 1099369. -/
theorem row_147967 : ordinaryPi (FullData.A.row (147967 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1099369) := ⟨Elkies28.K28Z038.datum237.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147967 : Fin 149155) 1099369
    Elkies28.K28Z038.datum237.translatedRoot Elkies28.K28Z038.datum238.translatedRoot Elkies28.K28Z038.datum239.translatedRoot
    Elkies28.K28Z038.datum237.exponent Elkies28.K28Z038.datum238.exponent Elkies28.K28Z038.datum239.exponent
    Elkies28.K28Z038.datum237.root Elkies28.K28Z038.datum238.root Elkies28.K28Z038.datum239.root
    85654 85655 85656
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum237 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum237 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum237 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85654, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum238 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum238 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum238 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85655, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum239 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum239 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum239 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85656, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147967) =
      [(85654, 2), (85655, 2), (85656, 2)])

/-- Fully split scalar CSR row 147968, above 1099391. -/
theorem row_147968 : ordinaryPi (FullData.A.row (147968 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1099391) := ⟨Elkies28.K28Z038.datum240.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147968 : Fin 149155) 1099391
    Elkies28.K28Z038.datum240.translatedRoot Elkies28.K28Z038.datum241.translatedRoot Elkies28.K28Z038.datum242.translatedRoot
    Elkies28.K28Z038.datum240.exponent Elkies28.K28Z038.datum241.exponent Elkies28.K28Z038.datum242.exponent
    Elkies28.K28Z038.datum240.root Elkies28.K28Z038.datum241.root Elkies28.K28Z038.datum242.root
    85657 85658 85659
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum240 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum240 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum240 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85657, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum241 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum241 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum241 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85658, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum242 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum242 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum242 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85659, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147968) =
      [(85657, 2), (85658, 2), (85659, 2)])

/-- Fully split scalar CSR row 147969, above 1099541. -/
theorem row_147969 : ordinaryPi (FullData.A.row (147969 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1099541) := ⟨Elkies28.K28Z038.datum248.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147969 : Fin 149155) 1099541
    Elkies28.K28Z038.datum248.translatedRoot Elkies28.K28Z038.datum249.translatedRoot Elkies28.K28Z038.datum250.translatedRoot
    Elkies28.K28Z038.datum248.exponent Elkies28.K28Z038.datum249.exponent Elkies28.K28Z038.datum250.exponent
    Elkies28.K28Z038.datum248.root Elkies28.K28Z038.datum249.root Elkies28.K28Z038.datum250.root
    85665 85666 85667
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum248 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum248 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum248 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85665, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum249 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum249 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum249 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85666, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum250 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum250 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum250 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85667, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147969) =
      [(85665, 2), (85666, 2), (85667, 2)])

/-- Fully split scalar CSR row 147970, above 1099589. -/
theorem row_147970 : ordinaryPi (FullData.A.row (147970 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1099589) := ⟨Elkies28.K28Z038.datum254.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147970 : Fin 149155) 1099589
    Elkies28.K28Z038.datum254.translatedRoot Elkies28.K28Z038.datum255.translatedRoot Elkies28.K28Z038.datum256.translatedRoot
    Elkies28.K28Z038.datum254.exponent Elkies28.K28Z038.datum255.exponent Elkies28.K28Z038.datum256.exponent
    Elkies28.K28Z038.datum254.root Elkies28.K28Z038.datum255.root Elkies28.K28Z038.datum256.root
    85671 85672 85673
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum254 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum254 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum254 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85671, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum255 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum255 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum255 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85672, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum256 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum256 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum256 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85673, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147970) =
      [(85671, 2), (85672, 2), (85673, 2)])

/-- Fully split scalar CSR row 147971, above 1099621. -/
theorem row_147971 : ordinaryPi (FullData.A.row (147971 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1099621) := ⟨Elkies28.K28Z038.datum257.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147971 : Fin 149155) 1099621
    Elkies28.K28Z038.datum257.translatedRoot Elkies28.K28Z038.datum258.translatedRoot Elkies28.K28Z038.datum259.translatedRoot
    Elkies28.K28Z038.datum257.exponent Elkies28.K28Z038.datum258.exponent Elkies28.K28Z038.datum259.exponent
    Elkies28.K28Z038.datum257.root Elkies28.K28Z038.datum258.root Elkies28.K28Z038.datum259.root
    85674 85675 85676
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum257 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum257 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum257 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85674, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum258 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum258 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum258 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85675, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum259 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum259 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum259 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85676, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147971) =
      [(85674, 2), (85675, 2), (85676, 2)])

/-- Fully split scalar CSR row 147972, above 1099687. -/
theorem row_147972 : ordinaryPi (FullData.A.row (147972 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1099687) := ⟨Elkies28.K28Z038.datum263.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147972 : Fin 149155) 1099687
    Elkies28.K28Z038.datum263.translatedRoot Elkies28.K28Z038.datum264.translatedRoot Elkies28.K28Z038.datum265.translatedRoot
    Elkies28.K28Z038.datum263.exponent Elkies28.K28Z038.datum264.exponent Elkies28.K28Z038.datum265.exponent
    Elkies28.K28Z038.datum263.root Elkies28.K28Z038.datum264.root Elkies28.K28Z038.datum265.root
    85680 85681 85682
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum263 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum263 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum263 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85680, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum264 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum264 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum264 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85681, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum265 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum265 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum265 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85682, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147972) =
      [(85680, 2), (85681, 2), (85682, 2)])

/-- Fully split scalar CSR row 147973, above 1099757. -/
theorem row_147973 : ordinaryPi (FullData.A.row (147973 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1099757) := ⟨Elkies28.K28Z038.datum270.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147973 : Fin 149155) 1099757
    Elkies28.K28Z038.datum270.translatedRoot Elkies28.K28Z038.datum271.translatedRoot Elkies28.K28Z038.datum272.translatedRoot
    Elkies28.K28Z038.datum270.exponent Elkies28.K28Z038.datum271.exponent Elkies28.K28Z038.datum272.exponent
    Elkies28.K28Z038.datum270.root Elkies28.K28Z038.datum271.root Elkies28.K28Z038.datum272.root
    85687 85688 85689
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum270 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum270 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum270 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85687, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum271 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum271 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum271 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85688, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum272 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum272 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum272 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85689, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147973) =
      [(85687, 2), (85688, 2), (85689, 2)])

/-- Fully split scalar CSR row 147974, above 1099783. -/
theorem row_147974 : ordinaryPi (FullData.A.row (147974 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1099783) := ⟨Elkies28.K28Z038.datum274.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147974 : Fin 149155) 1099783
    Elkies28.K28Z038.datum274.translatedRoot Elkies28.K28Z038.datum275.translatedRoot Elkies28.K28Z038.datum276.translatedRoot
    Elkies28.K28Z038.datum274.exponent Elkies28.K28Z038.datum275.exponent Elkies28.K28Z038.datum276.exponent
    Elkies28.K28Z038.datum274.root Elkies28.K28Z038.datum275.root Elkies28.K28Z038.datum276.root
    85691 85692 85693
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum274 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum274 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum274 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85691, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum275 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum275 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum275 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85692, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum276 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum276 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum276 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85693, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147974) =
      [(85691, 2), (85692, 2), (85693, 2)])

/-- Fully split scalar CSR row 147975, above 1099793. -/
theorem row_147975 : ordinaryPi (FullData.A.row (147975 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1099793) := ⟨Elkies28.K28Z038.datum277.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147975 : Fin 149155) 1099793
    Elkies28.K28Z038.datum277.translatedRoot Elkies28.K28Z038.datum278.translatedRoot Elkies28.K28Z038.datum279.translatedRoot
    Elkies28.K28Z038.datum277.exponent Elkies28.K28Z038.datum278.exponent Elkies28.K28Z038.datum279.exponent
    Elkies28.K28Z038.datum277.root Elkies28.K28Z038.datum278.root Elkies28.K28Z038.datum279.root
    85694 85695 85696
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum277 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum277 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum277 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85694, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum278 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum278 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum278 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85695, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum279 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum279 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum279 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85696, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147975) =
      [(85694, 2), (85695, 2), (85696, 2)])

/-- Fully split scalar CSR row 147976, above 1099961. -/
theorem row_147976 : ordinaryPi (FullData.A.row (147976 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1099961) := ⟨Elkies28.K28Z038.datum287.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147976 : Fin 149155) 1099961
    Elkies28.K28Z038.datum287.translatedRoot Elkies28.K28Z038.datum288.translatedRoot Elkies28.K28Z038.datum289.translatedRoot
    Elkies28.K28Z038.datum287.exponent Elkies28.K28Z038.datum288.exponent Elkies28.K28Z038.datum289.exponent
    Elkies28.K28Z038.datum287.root Elkies28.K28Z038.datum288.root Elkies28.K28Z038.datum289.root
    85704 85705 85706
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum287 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum287 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum287 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85704, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum288 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum288 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum288 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85705, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum289 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum289 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum289 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85706, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147976) =
      [(85704, 2), (85705, 2), (85706, 2)])

/-- Fully split scalar CSR row 147977, above 1100387. -/
theorem row_147977 : ordinaryPi (FullData.A.row (147977 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1100387) := ⟨Elkies28.K28Z038.datum307.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147977 : Fin 149155) 1100387
    Elkies28.K28Z038.datum307.translatedRoot Elkies28.K28Z038.datum308.translatedRoot Elkies28.K28Z038.datum309.translatedRoot
    Elkies28.K28Z038.datum307.exponent Elkies28.K28Z038.datum308.exponent Elkies28.K28Z038.datum309.exponent
    Elkies28.K28Z038.datum307.root Elkies28.K28Z038.datum308.root Elkies28.K28Z038.datum309.root
    85724 85725 85726
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum307 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum307 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum307 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85724, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum308 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum308 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum308 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum309 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum309 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum309 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85726, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147977) =
      [(85724, 2), (85725, 2), (85726, 2)])

/-- Fully split scalar CSR row 147978, above 1100467. -/
theorem row_147978 : ordinaryPi (FullData.A.row (147978 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1100467) := ⟨Elkies28.K28Z038.datum313.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147978 : Fin 149155) 1100467
    Elkies28.K28Z038.datum313.translatedRoot Elkies28.K28Z038.datum314.translatedRoot Elkies28.K28Z038.datum315.translatedRoot
    Elkies28.K28Z038.datum313.exponent Elkies28.K28Z038.datum314.exponent Elkies28.K28Z038.datum315.exponent
    Elkies28.K28Z038.datum313.root Elkies28.K28Z038.datum314.root Elkies28.K28Z038.datum315.root
    85730 85731 85732
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum313 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum313 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum313 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85730, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum314 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum314 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum314 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85731, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum315 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum315 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum315 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85732, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147978) =
      [(85730, 2), (85731, 2), (85732, 2)])

/-- Fully split scalar CSR row 147979, above 1100513. -/
theorem row_147979 : ordinaryPi (FullData.A.row (147979 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1100513) := ⟨Elkies28.K28Z038.datum319.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147979 : Fin 149155) 1100513
    Elkies28.K28Z038.datum319.translatedRoot Elkies28.K28Z038.datum320.translatedRoot Elkies28.K28Z038.datum321.translatedRoot
    Elkies28.K28Z038.datum319.exponent Elkies28.K28Z038.datum320.exponent Elkies28.K28Z038.datum321.exponent
    Elkies28.K28Z038.datum319.root Elkies28.K28Z038.datum320.root Elkies28.K28Z038.datum321.root
    85736 85737 85738
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum319 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum319 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum319 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85736, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum320 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum320 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum320 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85737, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum321 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum321 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum321 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85738, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147979) =
      [(85736, 2), (85737, 2), (85738, 2)])

/-- Fully split scalar CSR row 147980, above 1100641. -/
theorem row_147980 : ordinaryPi (FullData.A.row (147980 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1100641) := ⟨Elkies28.K28Z038.datum322.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147980 : Fin 149155) 1100641
    Elkies28.K28Z038.datum322.translatedRoot Elkies28.K28Z038.datum323.translatedRoot Elkies28.K28Z038.datum324.translatedRoot
    Elkies28.K28Z038.datum322.exponent Elkies28.K28Z038.datum323.exponent Elkies28.K28Z038.datum324.exponent
    Elkies28.K28Z038.datum322.root Elkies28.K28Z038.datum323.root Elkies28.K28Z038.datum324.root
    85739 85740 85741
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum322 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum322 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum322 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85739, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum323 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum323 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum323 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85740, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum324 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum324 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum324 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85741, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147980) =
      [(85739, 2), (85740, 2), (85741, 2)])

/-- Fully split scalar CSR row 147981, above 1100857. -/
theorem row_147981 : ordinaryPi (FullData.A.row (147981 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1100857) := ⟨Elkies28.K28Z038.datum335.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147981 : Fin 149155) 1100857
    Elkies28.K28Z038.datum335.translatedRoot Elkies28.K28Z038.datum336.translatedRoot Elkies28.K28Z038.datum337.translatedRoot
    Elkies28.K28Z038.datum335.exponent Elkies28.K28Z038.datum336.exponent Elkies28.K28Z038.datum337.exponent
    Elkies28.K28Z038.datum335.root Elkies28.K28Z038.datum336.root Elkies28.K28Z038.datum337.root
    85752 85753 85754
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum335 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum335 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum335 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85752, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum336 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum336 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum336 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85753, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum337 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum337 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum337 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85754, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147981) =
      [(85752, 2), (85753, 2), (85754, 2)])

/-- Fully split scalar CSR row 147982, above 1100887. -/
theorem row_147982 : ordinaryPi (FullData.A.row (147982 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1100887) := ⟨Elkies28.K28Z038.datum338.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147982 : Fin 149155) 1100887
    Elkies28.K28Z038.datum338.translatedRoot Elkies28.K28Z038.datum339.translatedRoot Elkies28.K28Z038.datum340.translatedRoot
    Elkies28.K28Z038.datum338.exponent Elkies28.K28Z038.datum339.exponent Elkies28.K28Z038.datum340.exponent
    Elkies28.K28Z038.datum338.root Elkies28.K28Z038.datum339.root Elkies28.K28Z038.datum340.root
    85755 85756 85757
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum338 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum338 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum338 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85755, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum339 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum339 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum339 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85756, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum340 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum340 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum340 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85757, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147982) =
      [(85755, 2), (85756, 2), (85757, 2)])

/-- Fully split scalar CSR row 147983, above 1100893. -/
theorem row_147983 : ordinaryPi (FullData.A.row (147983 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1100893) := ⟨Elkies28.K28Z038.datum341.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147983 : Fin 149155) 1100893
    Elkies28.K28Z038.datum341.translatedRoot Elkies28.K28Z038.datum342.translatedRoot Elkies28.K28Z038.datum343.translatedRoot
    Elkies28.K28Z038.datum341.exponent Elkies28.K28Z038.datum342.exponent Elkies28.K28Z038.datum343.exponent
    Elkies28.K28Z038.datum341.root Elkies28.K28Z038.datum342.root Elkies28.K28Z038.datum343.root
    85758 85759 85760
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum341 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum341 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum341 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85758, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum342 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum342 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum342 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85759, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum343 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum343 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum343 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85760, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147983) =
      [(85758, 2), (85759, 2), (85760, 2)])

/-- Fully split scalar CSR row 147984, above 1100947. -/
theorem row_147984 : ordinaryPi (FullData.A.row (147984 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1100947) := ⟨Elkies28.K28Z038.datum346.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147984 : Fin 149155) 1100947
    Elkies28.K28Z038.datum346.translatedRoot Elkies28.K28Z038.datum347.translatedRoot Elkies28.K28Z038.datum348.translatedRoot
    Elkies28.K28Z038.datum346.exponent Elkies28.K28Z038.datum347.exponent Elkies28.K28Z038.datum348.exponent
    Elkies28.K28Z038.datum346.root Elkies28.K28Z038.datum347.root Elkies28.K28Z038.datum348.root
    85763 85764 85765
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum346 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum346 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum346 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85763, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum347 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum347 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum347 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85764, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum348 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum348 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum348 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85765, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147984) =
      [(85763, 2), (85764, 2), (85765, 2)])

/-- Fully split scalar CSR row 147985, above 1101091. -/
theorem row_147985 : ordinaryPi (FullData.A.row (147985 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1101091) := ⟨Elkies28.K28Z038.datum350.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147985 : Fin 149155) 1101091
    Elkies28.K28Z038.datum350.translatedRoot Elkies28.K28Z038.datum351.translatedRoot Elkies28.K28Z038.datum352.translatedRoot
    Elkies28.K28Z038.datum350.exponent Elkies28.K28Z038.datum351.exponent Elkies28.K28Z038.datum352.exponent
    Elkies28.K28Z038.datum350.root Elkies28.K28Z038.datum351.root Elkies28.K28Z038.datum352.root
    85767 85768 85769
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum350 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum350 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum350 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85767, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum351 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum351 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum351 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85768, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum352 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum352 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum352 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85769, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147985) =
      [(85767, 2), (85768, 2), (85769, 2)])

/-- Fully split scalar CSR row 147986, above 1101229. -/
theorem row_147986 : ordinaryPi (FullData.A.row (147986 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1101229) := ⟨Elkies28.K28Z038.datum358.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147986 : Fin 149155) 1101229
    Elkies28.K28Z038.datum358.translatedRoot Elkies28.K28Z038.datum359.translatedRoot Elkies28.K28Z038.datum360.translatedRoot
    Elkies28.K28Z038.datum358.exponent Elkies28.K28Z038.datum359.exponent Elkies28.K28Z038.datum360.exponent
    Elkies28.K28Z038.datum358.root Elkies28.K28Z038.datum359.root Elkies28.K28Z038.datum360.root
    85775 85776 85777
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum358 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum358 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum358 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85775, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum359 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum359 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum359 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85776, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum360 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum360 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum360 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85777, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147986) =
      [(85775, 2), (85776, 2), (85777, 2)])

/-- Fully split scalar CSR row 147987, above 1101253. -/
theorem row_147987 : ordinaryPi (FullData.A.row (147987 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1101253) := ⟨Elkies28.K28Z038.datum361.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147987 : Fin 149155) 1101253
    Elkies28.K28Z038.datum361.translatedRoot Elkies28.K28Z038.datum362.translatedRoot Elkies28.K28Z038.datum363.translatedRoot
    Elkies28.K28Z038.datum361.exponent Elkies28.K28Z038.datum362.exponent Elkies28.K28Z038.datum363.exponent
    Elkies28.K28Z038.datum361.root Elkies28.K28Z038.datum362.root Elkies28.K28Z038.datum363.root
    85778 85779 85780
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum361 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum361 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum361 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85778, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum362 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum362 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum362 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85779, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum363 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum363 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum363 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85780, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147987) =
      [(85778, 2), (85779, 2), (85780, 2)])

/-- Fully split scalar CSR row 147988, above 1101283. -/
theorem row_147988 : ordinaryPi (FullData.A.row (147988 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1101283) := ⟨Elkies28.K28Z038.datum364.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147988 : Fin 149155) 1101283
    Elkies28.K28Z038.datum364.translatedRoot Elkies28.K28Z038.datum365.translatedRoot Elkies28.K28Z038.datum366.translatedRoot
    Elkies28.K28Z038.datum364.exponent Elkies28.K28Z038.datum365.exponent Elkies28.K28Z038.datum366.exponent
    Elkies28.K28Z038.datum364.root Elkies28.K28Z038.datum365.root Elkies28.K28Z038.datum366.root
    85781 85782 85783
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum364 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum364 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum364 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85781, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum365 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum365 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum365 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85782, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum366 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum366 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum366 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85783, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147988) =
      [(85781, 2), (85782, 2), (85783, 2)])

/-- Fully split scalar CSR row 147989, above 1101319. -/
theorem row_147989 : ordinaryPi (FullData.A.row (147989 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1101319) := ⟨Elkies28.K28Z038.datum368.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147989 : Fin 149155) 1101319
    Elkies28.K28Z038.datum368.translatedRoot Elkies28.K28Z038.datum369.translatedRoot Elkies28.K28Z038.datum370.translatedRoot
    Elkies28.K28Z038.datum368.exponent Elkies28.K28Z038.datum369.exponent Elkies28.K28Z038.datum370.exponent
    Elkies28.K28Z038.datum368.root Elkies28.K28Z038.datum369.root Elkies28.K28Z038.datum370.root
    85785 85786 85787
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum368 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum368 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum368 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85785, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum369 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum369 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum369 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85786, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum370 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum370 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum370 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85787, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147989) =
      [(85785, 2), (85786, 2), (85787, 2)])

/-- Fully split scalar CSR row 147990, above 1101473. -/
theorem row_147990 : ordinaryPi (FullData.A.row (147990 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1101473) := ⟨Elkies28.K28Z038.datum381.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147990 : Fin 149155) 1101473
    Elkies28.K28Z038.datum381.translatedRoot Elkies28.K28Z038.datum382.translatedRoot Elkies28.K28Z038.datum383.translatedRoot
    Elkies28.K28Z038.datum381.exponent Elkies28.K28Z038.datum382.exponent Elkies28.K28Z038.datum383.exponent
    Elkies28.K28Z038.datum381.root Elkies28.K28Z038.datum382.root Elkies28.K28Z038.datum383.root
    85798 85799 85800
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum381 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum381 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum381 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85798, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum382 ∈ Elkies28.K28C428.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum382 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum382 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85799, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum383 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum383 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum383 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85800, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147990) =
      [(85798, 2), (85799, 2), (85800, 2)])

/-- Fully split scalar CSR row 147991, above 1101533. -/
theorem row_147991 : ordinaryPi (FullData.A.row (147991 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1101533) := ⟨Elkies28.K28Z038.datum386.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147991 : Fin 149155) 1101533
    Elkies28.K28Z038.datum386.translatedRoot Elkies28.K28Z038.datum387.translatedRoot Elkies28.K28Z038.datum388.translatedRoot
    Elkies28.K28Z038.datum386.exponent Elkies28.K28Z038.datum387.exponent Elkies28.K28Z038.datum388.exponent
    Elkies28.K28Z038.datum386.root Elkies28.K28Z038.datum387.root Elkies28.K28Z038.datum388.root
    85803 85804 85805
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum386 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum386 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum386 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85803, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum387 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum387 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum387 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85804, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum388 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum388 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum388 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85805, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147991) =
      [(85803, 2), (85804, 2), (85805, 2)])

/-- Fully split scalar CSR row 147992, above 1101767. -/
theorem row_147992 : ordinaryPi (FullData.A.row (147992 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1101767) := ⟨Elkies28.K28Z038.datum401.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147992 : Fin 149155) 1101767
    Elkies28.K28Z038.datum401.translatedRoot Elkies28.K28Z038.datum402.translatedRoot Elkies28.K28Z038.datum403.translatedRoot
    Elkies28.K28Z038.datum401.exponent Elkies28.K28Z038.datum402.exponent Elkies28.K28Z038.datum403.exponent
    Elkies28.K28Z038.datum401.root Elkies28.K28Z038.datum402.root Elkies28.K28Z038.datum403.root
    85818 85819 85820
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum401 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum401 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum401 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum401 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum401 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85818, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum402 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum402 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum402 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum402 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum402 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85819, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum403 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum403 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum403 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum403 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum403 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85820, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147992) =
      [(85818, 2), (85819, 2), (85820, 2)])

/-- Fully split scalar CSR row 147993, above 1101967. -/
theorem row_147993 : ordinaryPi (FullData.A.row (147993 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1101967) := ⟨Elkies28.K28Z038.datum413.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147993 : Fin 149155) 1101967
    Elkies28.K28Z038.datum413.translatedRoot Elkies28.K28Z038.datum414.translatedRoot Elkies28.K28Z038.datum415.translatedRoot
    Elkies28.K28Z038.datum413.exponent Elkies28.K28Z038.datum414.exponent Elkies28.K28Z038.datum415.exponent
    Elkies28.K28Z038.datum413.root Elkies28.K28Z038.datum414.root Elkies28.K28Z038.datum415.root
    85830 85831 85832
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum413 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum413 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum413 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum413 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum413 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85830, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum414 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum414 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum414 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum414 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum414 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85831, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum415 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum415 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum415 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum415 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum415 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85832, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147993) =
      [(85830, 2), (85831, 2), (85832, 2)])

/-- Fully split scalar CSR row 147994, above 1102007. -/
theorem row_147994 : ordinaryPi (FullData.A.row (147994 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1102007) := ⟨Elkies28.K28Z038.datum416.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147994 : Fin 149155) 1102007
    Elkies28.K28Z038.datum416.translatedRoot Elkies28.K28Z038.datum417.translatedRoot Elkies28.K28Z038.datum418.translatedRoot
    Elkies28.K28Z038.datum416.exponent Elkies28.K28Z038.datum417.exponent Elkies28.K28Z038.datum418.exponent
    Elkies28.K28Z038.datum416.root Elkies28.K28Z038.datum417.root Elkies28.K28Z038.datum418.root
    85833 85834 85835
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum416 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum416 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum416 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum416 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum416 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum417 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum417 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum417 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum417 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum417 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85834, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum418 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum418 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum418 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum418 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum418 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85835, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147994) =
      [(85833, 2), (85834, 2), (85835, 2)])

/-- Fully split scalar CSR row 147995, above 1102111. -/
theorem row_147995 : ordinaryPi (FullData.A.row (147995 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1102111) := ⟨Elkies28.K28Z038.datum421.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147995 : Fin 149155) 1102111
    Elkies28.K28Z038.datum421.translatedRoot Elkies28.K28Z038.datum422.translatedRoot Elkies28.K28Z038.datum423.translatedRoot
    Elkies28.K28Z038.datum421.exponent Elkies28.K28Z038.datum422.exponent Elkies28.K28Z038.datum423.exponent
    Elkies28.K28Z038.datum421.root Elkies28.K28Z038.datum422.root Elkies28.K28Z038.datum423.root
    85838 85839 85840
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum421 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum421 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum421 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum421 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum421 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85838, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum422 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum422 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum422 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum422 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum422 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85839, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum423 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum423 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum423 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum423 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum423 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85840, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147995) =
      [(85838, 2), (85839, 2), (85840, 2)])

/-- Fully split scalar CSR row 147996, above 1102463. -/
theorem row_147996 : ordinaryPi (FullData.A.row (147996 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1102463) := ⟨Elkies28.K28Z038.datum442.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147996 : Fin 149155) 1102463
    Elkies28.K28Z038.datum442.translatedRoot Elkies28.K28Z038.datum443.translatedRoot Elkies28.K28Z038.datum444.translatedRoot
    Elkies28.K28Z038.datum442.exponent Elkies28.K28Z038.datum443.exponent Elkies28.K28Z038.datum444.exponent
    Elkies28.K28Z038.datum442.root Elkies28.K28Z038.datum443.root Elkies28.K28Z038.datum444.root
    85859 85860 85861
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum442 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum442 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum442 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum442 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum442 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85859, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum443 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum443 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum443 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum443 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum443 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85860, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum444 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum444 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum444 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum444 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum444 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85861, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147996) =
      [(85859, 2), (85860, 2), (85861, 2)])

/-- Fully split scalar CSR row 147997, above 1102523. -/
theorem row_147997 : ordinaryPi (FullData.A.row (147997 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1102523) := ⟨Elkies28.K28Z038.datum447.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147997 : Fin 149155) 1102523
    Elkies28.K28Z038.datum447.translatedRoot Elkies28.K28Z038.datum448.translatedRoot Elkies28.K28Z038.datum449.translatedRoot
    Elkies28.K28Z038.datum447.exponent Elkies28.K28Z038.datum448.exponent Elkies28.K28Z038.datum449.exponent
    Elkies28.K28Z038.datum447.root Elkies28.K28Z038.datum448.root Elkies28.K28Z038.datum449.root
    85864 85865 85866
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum447 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum447 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum447 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum447 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum447 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85864, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum448 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum448 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum448 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum448 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum448 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85865, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum449 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum449 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum449 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum449 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum449 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85866, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147997) =
      [(85864, 2), (85865, 2), (85866, 2)])

/-- Fully split scalar CSR row 147998, above 1102679. -/
theorem row_147998 : ordinaryPi (FullData.A.row (147998 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1102679) := ⟨Elkies28.K28Z038.datum454.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147998 : Fin 149155) 1102679
    Elkies28.K28Z038.datum454.translatedRoot Elkies28.K28Z038.datum455.translatedRoot Elkies28.K28Z038.datum456.translatedRoot
    Elkies28.K28Z038.datum454.exponent Elkies28.K28Z038.datum455.exponent Elkies28.K28Z038.datum456.exponent
    Elkies28.K28Z038.datum454.root Elkies28.K28Z038.datum455.root Elkies28.K28Z038.datum456.root
    85871 85872 85873
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum454 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum454 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum454 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum454 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum454 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85871, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum455 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum455 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum455 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum455 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum455 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85872, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum456 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum456 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum456 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum456 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum456 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85873, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147998) =
      [(85871, 2), (85872, 2), (85873, 2)])

/-- Fully split scalar CSR row 147999, above 1102681. -/
theorem row_147999 : ordinaryPi (FullData.A.row (147999 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1102681) := ⟨Elkies28.K28Z038.datum457.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147999 : Fin 149155) 1102681
    Elkies28.K28Z038.datum457.translatedRoot Elkies28.K28Z038.datum458.translatedRoot Elkies28.K28Z038.datum459.translatedRoot
    Elkies28.K28Z038.datum457.exponent Elkies28.K28Z038.datum458.exponent Elkies28.K28Z038.datum459.exponent
    Elkies28.K28Z038.datum457.root Elkies28.K28Z038.datum458.root Elkies28.K28Z038.datum459.root
    85874 85875 85876
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum457 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum457 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum457 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum457 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum457 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85874, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum458 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum458 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum458 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum458 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum458 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85875, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum459 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum459 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum459 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum459 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum459 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85876, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147999) =
      [(85874, 2), (85875, 2), (85876, 2)])

/-- Fully split scalar CSR row 148000, above 1102979. -/
theorem row_148000 : ordinaryPi (FullData.A.row (148000 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1102979) := ⟨Elkies28.K28Z038.datum476.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148000 : Fin 149155) 1102979
    Elkies28.K28Z038.datum476.translatedRoot Elkies28.K28Z038.datum477.translatedRoot Elkies28.K28Z038.datum478.translatedRoot
    Elkies28.K28Z038.datum476.exponent Elkies28.K28Z038.datum477.exponent Elkies28.K28Z038.datum478.exponent
    Elkies28.K28Z038.datum476.root Elkies28.K28Z038.datum477.root Elkies28.K28Z038.datum478.root
    85893 85894 85895
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum476 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum476 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum476 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum476 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum476 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85893, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum477 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum477 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum477 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum477 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum477 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85894, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum478 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum478 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum478 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum478 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum478 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85895, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148000) =
      [(85893, 2), (85894, 2), (85895, 2)])

/-- Fully split scalar CSR row 148001, above 1102999. -/
theorem row_148001 : ordinaryPi (FullData.A.row (148001 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1102999) := ⟨Elkies28.K28Z038.datum480.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148001 : Fin 149155) 1102999
    Elkies28.K28Z038.datum480.translatedRoot Elkies28.K28Z038.datum481.translatedRoot Elkies28.K28Z038.datum482.translatedRoot
    Elkies28.K28Z038.datum480.exponent Elkies28.K28Z038.datum481.exponent Elkies28.K28Z038.datum482.exponent
    Elkies28.K28Z038.datum480.root Elkies28.K28Z038.datum481.root Elkies28.K28Z038.datum482.root
    85897 85898 85899
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum480 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum480 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum480 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum480 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum480 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85897, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum481 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum481 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum481 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum481 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum481 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85898, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum482 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum482 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum482 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum482 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum482 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85899, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148001) =
      [(85897, 2), (85898, 2), (85899, 2)])

/-- Fully split scalar CSR row 148002, above 1103059. -/
theorem row_148002 : ordinaryPi (FullData.A.row (148002 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1103059) := ⟨Elkies28.K28Z038.datum485.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148002 : Fin 149155) 1103059
    Elkies28.K28Z038.datum485.translatedRoot Elkies28.K28Z038.datum486.translatedRoot Elkies28.K28Z038.datum487.translatedRoot
    Elkies28.K28Z038.datum485.exponent Elkies28.K28Z038.datum486.exponent Elkies28.K28Z038.datum487.exponent
    Elkies28.K28Z038.datum485.root Elkies28.K28Z038.datum486.root Elkies28.K28Z038.datum487.root
    85902 85903 85904
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum485 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum485 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum485 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum485 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum485 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85902, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum486 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum486 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum486 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum486 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum486 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85903, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum487 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum487 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum487 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum487 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum487 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85904, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148002) =
      [(85902, 2), (85903, 2), (85904, 2)])

/-- Fully split scalar CSR row 148003, above 1103107. -/
theorem row_148003 : ordinaryPi (FullData.A.row (148003 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1103107) := ⟨Elkies28.K28Z038.datum490.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148003 : Fin 149155) 1103107
    Elkies28.K28Z038.datum490.translatedRoot Elkies28.K28Z038.datum491.translatedRoot Elkies28.K28Z038.datum492.translatedRoot
    Elkies28.K28Z038.datum490.exponent Elkies28.K28Z038.datum491.exponent Elkies28.K28Z038.datum492.exponent
    Elkies28.K28Z038.datum490.root Elkies28.K28Z038.datum491.root Elkies28.K28Z038.datum492.root
    85907 85908 85909
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum490 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum490 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum490 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum490 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum490 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85907, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum491 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum491 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum491 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum491 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum491 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85908, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum492 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum492 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum492 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum492 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum492 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85909, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148003) =
      [(85907, 2), (85908, 2), (85909, 2)])

/-- Fully split scalar CSR row 148004, above 1103143. -/
theorem row_148004 : ordinaryPi (FullData.A.row (148004 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1103143) := ⟨Elkies28.K28Z038.datum494.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148004 : Fin 149155) 1103143
    Elkies28.K28Z038.datum494.translatedRoot Elkies28.K28Z038.datum495.translatedRoot Elkies28.K28Z038.datum496.translatedRoot
    Elkies28.K28Z038.datum494.exponent Elkies28.K28Z038.datum495.exponent Elkies28.K28Z038.datum496.exponent
    Elkies28.K28Z038.datum494.root Elkies28.K28Z038.datum495.root Elkies28.K28Z038.datum496.root
    85911 85912 85913
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum494 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum494 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum494 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum494 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum494 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85911, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum495 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum495 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum495 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum495 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum495 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85912, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum496 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum496 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum496 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum496 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum496 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85913, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148004) =
      [(85911, 2), (85912, 2), (85913, 2)])

/-- Fully split scalar CSR row 148005, above 1103183. -/
theorem row_148005 : ordinaryPi (FullData.A.row (148005 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1103183) := ⟨Elkies28.K28Z038.datum497.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148005 : Fin 149155) 1103183
    Elkies28.K28Z038.datum497.translatedRoot Elkies28.K28Z038.datum498.translatedRoot Elkies28.K28Z038.datum499.translatedRoot
    Elkies28.K28Z038.datum497.exponent Elkies28.K28Z038.datum498.exponent Elkies28.K28Z038.datum499.exponent
    Elkies28.K28Z038.datum497.root Elkies28.K28Z038.datum498.root Elkies28.K28Z038.datum499.root
    85914 85915 85916
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum497 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum497 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum497 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum497 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum497 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85914, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum498 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum498 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum498 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum498 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum498 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85915, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum499 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum499 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum499 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum499 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum499 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85916, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148005) =
      [(85914, 2), (85915, 2), (85916, 2)])

/-- Fully split scalar CSR row 148006, above 1103257. -/
theorem row_148006 : ordinaryPi (FullData.A.row (148006 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1103257) := ⟨Elkies28.K28Z038.datum503.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148006 : Fin 149155) 1103257
    Elkies28.K28Z038.datum503.translatedRoot Elkies28.K28Z038.datum504.translatedRoot Elkies28.K28Z038.datum505.translatedRoot
    Elkies28.K28Z038.datum503.exponent Elkies28.K28Z038.datum504.exponent Elkies28.K28Z038.datum505.exponent
    Elkies28.K28Z038.datum503.root Elkies28.K28Z038.datum504.root Elkies28.K28Z038.datum505.root
    85920 85921 85922
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum503 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum503 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum503 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum503 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum503 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85920, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum504 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum504 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum504 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum504 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum504 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85921, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum505 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum505 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum505 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum505 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum505 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85922, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148006) =
      [(85920, 2), (85921, 2), (85922, 2)])

/-- Fully split scalar CSR row 148007, above 1103279. -/
theorem row_148007 : ordinaryPi (FullData.A.row (148007 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1103279) := ⟨Elkies28.K28Z038.datum506.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148007 : Fin 149155) 1103279
    Elkies28.K28Z038.datum506.translatedRoot Elkies28.K28Z038.datum507.translatedRoot Elkies28.K28Z038.datum508.translatedRoot
    Elkies28.K28Z038.datum506.exponent Elkies28.K28Z038.datum507.exponent Elkies28.K28Z038.datum508.exponent
    Elkies28.K28Z038.datum506.root Elkies28.K28Z038.datum507.root Elkies28.K28Z038.datum508.root
    85923 85924 85925
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum506 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum506 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum506 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum506 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum506 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85923, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum507 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum507 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum507 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum507 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum507 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85924, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum508 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum508 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum508 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum508 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum508 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85925, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148007) =
      [(85923, 2), (85924, 2), (85925, 2)])

/-- Fully split scalar CSR row 148008, above 1103339. -/
theorem row_148008 : ordinaryPi (FullData.A.row (148008 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1103339) := ⟨Elkies28.K28Z038.datum510.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148008 : Fin 149155) 1103339
    Elkies28.K28Z038.datum510.translatedRoot Elkies28.K28Z038.datum511.translatedRoot Elkies28.K28Z038.datum512.translatedRoot
    Elkies28.K28Z038.datum510.exponent Elkies28.K28Z038.datum511.exponent Elkies28.K28Z038.datum512.exponent
    Elkies28.K28Z038.datum510.root Elkies28.K28Z038.datum511.root Elkies28.K28Z038.datum512.root
    85927 85928 85929
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum510 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum510 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum510 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum510 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum510 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85927, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum511 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum511 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum511 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum511 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum511 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85928, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum512 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum512 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum512 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum512 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum512 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85929, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148008) =
      [(85927, 2), (85928, 2), (85929, 2)])

/-- Fully split scalar CSR row 148009, above 1103449. -/
theorem row_148009 : ordinaryPi (FullData.A.row (148009 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1103449) := ⟨Elkies28.K28Z038.datum517.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148009 : Fin 149155) 1103449
    Elkies28.K28Z038.datum517.translatedRoot Elkies28.K28Z038.datum518.translatedRoot Elkies28.K28Z038.datum519.translatedRoot
    Elkies28.K28Z038.datum517.exponent Elkies28.K28Z038.datum518.exponent Elkies28.K28Z038.datum519.exponent
    Elkies28.K28Z038.datum517.root Elkies28.K28Z038.datum518.root Elkies28.K28Z038.datum519.root
    85934 85935 85936
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum517 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum517 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum517 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum517 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum517 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum518 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum518 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum518 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum518 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum518 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85935, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum519 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum519 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum519 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum519 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum519 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85936, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148009) =
      [(85934, 2), (85935, 2), (85936, 2)])

/-- Fully split scalar CSR row 148010, above 1103497. -/
theorem row_148010 : ordinaryPi (FullData.A.row (148010 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1103497) := ⟨Elkies28.K28Z038.datum520.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148010 : Fin 149155) 1103497
    Elkies28.K28Z038.datum520.translatedRoot Elkies28.K28Z038.datum521.translatedRoot Elkies28.K28Z038.datum522.translatedRoot
    Elkies28.K28Z038.datum520.exponent Elkies28.K28Z038.datum521.exponent Elkies28.K28Z038.datum522.exponent
    Elkies28.K28Z038.datum520.root Elkies28.K28Z038.datum521.root Elkies28.K28Z038.datum522.root
    85937 85938 85939
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum520 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum520 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum520 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum520 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum520 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85937, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum521 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum521 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum521 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum521 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum521 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85938, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum522 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum522 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum522 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum522 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum522 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85939, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148010) =
      [(85937, 2), (85938, 2), (85939, 2)])

/-- Fully split scalar CSR row 148011, above 1103639. -/
theorem row_148011 : ordinaryPi (FullData.A.row (148011 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1103639) := ⟨Elkies28.K28Z038.datum529.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148011 : Fin 149155) 1103639
    Elkies28.K28Z038.datum529.translatedRoot Elkies28.K28Z038.datum530.translatedRoot Elkies28.K28Z038.datum531.translatedRoot
    Elkies28.K28Z038.datum529.exponent Elkies28.K28Z038.datum530.exponent Elkies28.K28Z038.datum531.exponent
    Elkies28.K28Z038.datum529.root Elkies28.K28Z038.datum530.root Elkies28.K28Z038.datum531.root
    85946 85947 85948
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum529 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum529 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum529 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum529 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum529 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85946, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum530 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum530 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum530 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum530 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum530 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85947, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum531 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum531 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum531 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum531 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum531 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85948, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148011) =
      [(85946, 2), (85947, 2), (85948, 2)])

/-- Fully split scalar CSR row 148012, above 1103749. -/
theorem row_148012 : ordinaryPi (FullData.A.row (148012 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1103749) := ⟨Elkies28.K28Z038.datum534.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148012 : Fin 149155) 1103749
    Elkies28.K28Z038.datum534.translatedRoot Elkies28.K28Z038.datum535.translatedRoot Elkies28.K28Z038.datum536.translatedRoot
    Elkies28.K28Z038.datum534.exponent Elkies28.K28Z038.datum535.exponent Elkies28.K28Z038.datum536.exponent
    Elkies28.K28Z038.datum534.root Elkies28.K28Z038.datum535.root Elkies28.K28Z038.datum536.root
    85951 85952 85953
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum534 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum534 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum534 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum534 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum534 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85951, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum535 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum535 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum535 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum535 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum535 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85952, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum536 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum536 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum536 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum536 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum536 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85953, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148012) =
      [(85951, 2), (85952, 2), (85953, 2)])

/-- Fully split scalar CSR row 148013, above 1103779. -/
theorem row_148013 : ordinaryPi (FullData.A.row (148013 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1103779) := ⟨Elkies28.K28Z038.datum537.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148013 : Fin 149155) 1103779
    Elkies28.K28Z038.datum537.translatedRoot Elkies28.K28Z038.datum538.translatedRoot Elkies28.K28Z038.datum539.translatedRoot
    Elkies28.K28Z038.datum537.exponent Elkies28.K28Z038.datum538.exponent Elkies28.K28Z038.datum539.exponent
    Elkies28.K28Z038.datum537.root Elkies28.K28Z038.datum538.root Elkies28.K28Z038.datum539.root
    85954 85955 85956
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum537 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum537 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum537 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum537 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum537 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85954, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum538 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum538 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum538 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum538 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum538 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85955, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum539 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum539 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum539 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum539 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum539 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85956, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148013) =
      [(85954, 2), (85955, 2), (85956, 2)])

/-- Fully split scalar CSR row 148014, above 1103911. -/
theorem row_148014 : ordinaryPi (FullData.A.row (148014 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1103911) := ⟨Elkies28.K28Z038.datum546.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148014 : Fin 149155) 1103911
    Elkies28.K28Z038.datum546.translatedRoot Elkies28.K28Z038.datum547.translatedRoot Elkies28.K28Z038.datum548.translatedRoot
    Elkies28.K28Z038.datum546.exponent Elkies28.K28Z038.datum547.exponent Elkies28.K28Z038.datum548.exponent
    Elkies28.K28Z038.datum546.root Elkies28.K28Z038.datum547.root Elkies28.K28Z038.datum548.root
    85963 85964 85965
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum546 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum546 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum546 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum546 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum546 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85963, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum547 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum547 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum547 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum547 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum547 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85964, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum548 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum548 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum548 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum548 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum548 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85965, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148014) =
      [(85963, 2), (85964, 2), (85965, 2)])

/-- Fully split scalar CSR row 148015, above 1103933. -/
theorem row_148015 : ordinaryPi (FullData.A.row (148015 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1103933) := ⟨Elkies28.K28Z038.datum550.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148015 : Fin 149155) 1103933
    Elkies28.K28Z038.datum550.translatedRoot Elkies28.K28Z038.datum551.translatedRoot Elkies28.K28Z038.datum552.translatedRoot
    Elkies28.K28Z038.datum550.exponent Elkies28.K28Z038.datum551.exponent Elkies28.K28Z038.datum552.exponent
    Elkies28.K28Z038.datum550.root Elkies28.K28Z038.datum551.root Elkies28.K28Z038.datum552.root
    85967 85968 85969
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum550 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum550 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum550 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum550 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum550 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85967, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum551 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum551 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum551 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum551 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum551 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85968, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum552 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum552 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum552 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum552 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum552 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85969, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148015) =
      [(85967, 2), (85968, 2), (85969, 2)])

/-- Fully split scalar CSR row 148016, above 1104241. -/
theorem row_148016 : ordinaryPi (FullData.A.row (148016 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1104241) := ⟨Elkies28.K28Z038.datum563.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148016 : Fin 149155) 1104241
    Elkies28.K28Z038.datum563.translatedRoot Elkies28.K28Z038.datum564.translatedRoot Elkies28.K28Z038.datum565.translatedRoot
    Elkies28.K28Z038.datum563.exponent Elkies28.K28Z038.datum564.exponent Elkies28.K28Z038.datum565.exponent
    Elkies28.K28Z038.datum563.root Elkies28.K28Z038.datum564.root Elkies28.K28Z038.datum565.root
    85980 85981 85982
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum563 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum563 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum563 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum563 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum563 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85980, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum564 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum564 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum564 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum564 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum564 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85981, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum565 ∈ Elkies28.K28C429.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum565 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum565 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum565 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum565 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85982, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148016) =
      [(85980, 2), (85981, 2), (85982, 2)])

/-- Fully split scalar CSR row 148017, above 1104619. -/
theorem row_148017 : ordinaryPi (FullData.A.row (148017 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1104619) := ⟨Elkies28.K28Z038.datum583.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148017 : Fin 149155) 1104619
    Elkies28.K28Z038.datum583.translatedRoot Elkies28.K28Z038.datum584.translatedRoot Elkies28.K28Z038.datum585.translatedRoot
    Elkies28.K28Z038.datum583.exponent Elkies28.K28Z038.datum584.exponent Elkies28.K28Z038.datum585.exponent
    Elkies28.K28Z038.datum583.root Elkies28.K28Z038.datum584.root Elkies28.K28Z038.datum585.root
    86000 86001 86002
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum583 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum583 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum583 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum583 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum583 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86000, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum584 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum584 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum584 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum584 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum584 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86001, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum585 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum585 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum585 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum585 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum585 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86002, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148017) =
      [(86000, 2), (86001, 2), (86002, 2)])

/-- Fully split scalar CSR row 148018, above 1104703. -/
theorem row_148018 : ordinaryPi (FullData.A.row (148018 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1104703) := ⟨Elkies28.K28Z038.datum588.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148018 : Fin 149155) 1104703
    Elkies28.K28Z038.datum588.translatedRoot Elkies28.K28Z038.datum589.translatedRoot Elkies28.K28Z038.datum590.translatedRoot
    Elkies28.K28Z038.datum588.exponent Elkies28.K28Z038.datum589.exponent Elkies28.K28Z038.datum590.exponent
    Elkies28.K28Z038.datum588.root Elkies28.K28Z038.datum589.root Elkies28.K28Z038.datum590.root
    86005 86006 86007
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum588 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum588 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum588 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum588 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum588 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86005, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum589 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum589 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum589 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum589 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum589 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86006, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum590 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum590 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum590 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum590 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum590 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86007, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148018) =
      [(86005, 2), (86006, 2), (86007, 2)])

/-- Fully split scalar CSR row 148019, above 1104769. -/
theorem row_148019 : ordinaryPi (FullData.A.row (148019 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1104769) := ⟨Elkies28.K28Z038.datum596.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148019 : Fin 149155) 1104769
    Elkies28.K28Z038.datum596.translatedRoot Elkies28.K28Z038.datum597.translatedRoot Elkies28.K28Z038.datum598.translatedRoot
    Elkies28.K28Z038.datum596.exponent Elkies28.K28Z038.datum597.exponent Elkies28.K28Z038.datum598.exponent
    Elkies28.K28Z038.datum596.root Elkies28.K28Z038.datum597.root Elkies28.K28Z038.datum598.root
    86013 86014 86015
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum596 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum596 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum596 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum596 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum596 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86013, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum597 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum597 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum597 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum597 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum597 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86014, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum598 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum598 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum598 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum598 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum598 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86015, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148019) =
      [(86013, 2), (86014, 2), (86015, 2)])

/-- Fully split scalar CSR row 148020, above 1105333. -/
theorem row_148020 : ordinaryPi (FullData.A.row (148020 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1105333) := ⟨Elkies28.K28Z038.datum627.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148020 : Fin 149155) 1105333
    Elkies28.K28Z038.datum627.translatedRoot Elkies28.K28Z038.datum628.translatedRoot Elkies28.K28Z038.datum629.translatedRoot
    Elkies28.K28Z038.datum627.exponent Elkies28.K28Z038.datum628.exponent Elkies28.K28Z038.datum629.exponent
    Elkies28.K28Z038.datum627.root Elkies28.K28Z038.datum628.root Elkies28.K28Z038.datum629.root
    86044 86045 86046
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum627 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum627 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum627 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum627 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum627 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86044, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum628 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum628 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum628 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum628 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum628 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86045, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum629 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum629 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum629 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum629 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum629 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86046, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148020) =
      [(86044, 2), (86045, 2), (86046, 2)])

/-- Fully split scalar CSR row 148021, above 1105397. -/
theorem row_148021 : ordinaryPi (FullData.A.row (148021 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1105397) := ⟨Elkies28.K28Z038.datum632.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148021 : Fin 149155) 1105397
    Elkies28.K28Z038.datum632.translatedRoot Elkies28.K28Z038.datum633.translatedRoot Elkies28.K28Z038.datum634.translatedRoot
    Elkies28.K28Z038.datum632.exponent Elkies28.K28Z038.datum633.exponent Elkies28.K28Z038.datum634.exponent
    Elkies28.K28Z038.datum632.root Elkies28.K28Z038.datum633.root Elkies28.K28Z038.datum634.root
    86049 86050 86051
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum632 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum632 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum632 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum632 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum632 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86049, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum633 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum633 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum633 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum633 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum633 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86050, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum634 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum634 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum634 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum634 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum634 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86051, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148021) =
      [(86049, 2), (86050, 2), (86051, 2)])

/-- Fully split scalar CSR row 148022, above 1105519. -/
theorem row_148022 : ordinaryPi (FullData.A.row (148022 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1105519) := ⟨Elkies28.K28Z038.datum638.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148022 : Fin 149155) 1105519
    Elkies28.K28Z038.datum638.translatedRoot Elkies28.K28Z038.datum639.translatedRoot Elkies28.K28Z038.datum640.translatedRoot
    Elkies28.K28Z038.datum638.exponent Elkies28.K28Z038.datum639.exponent Elkies28.K28Z038.datum640.exponent
    Elkies28.K28Z038.datum638.root Elkies28.K28Z038.datum639.root Elkies28.K28Z038.datum640.root
    86055 86056 86057
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum638 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum638 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum638 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum638 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum638 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86055, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum639 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum639 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum639 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum639 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum639 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86056, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum640 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum640 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum640 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum640 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum640 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86057, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148022) =
      [(86055, 2), (86056, 2), (86057, 2)])

/-- Fully split scalar CSR row 148023, above 1105583. -/
theorem row_148023 : ordinaryPi (FullData.A.row (148023 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1105583) := ⟨Elkies28.K28Z038.datum643.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148023 : Fin 149155) 1105583
    Elkies28.K28Z038.datum643.translatedRoot Elkies28.K28Z038.datum644.translatedRoot Elkies28.K28Z038.datum645.translatedRoot
    Elkies28.K28Z038.datum643.exponent Elkies28.K28Z038.datum644.exponent Elkies28.K28Z038.datum645.exponent
    Elkies28.K28Z038.datum643.root Elkies28.K28Z038.datum644.root Elkies28.K28Z038.datum645.root
    86060 86061 86062
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum643 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum643 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum643 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum643 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum643 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86060, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum644 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum644 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum644 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum644 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum644 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86061, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum645 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum645 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum645 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum645 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum645 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86062, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148023) =
      [(86060, 2), (86061, 2), (86062, 2)])

/-- Fully split scalar CSR row 148024, above 1105589. -/
theorem row_148024 : ordinaryPi (FullData.A.row (148024 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1105589) := ⟨Elkies28.K28Z038.datum646.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148024 : Fin 149155) 1105589
    Elkies28.K28Z038.datum646.translatedRoot Elkies28.K28Z038.datum647.translatedRoot Elkies28.K28Z038.datum648.translatedRoot
    Elkies28.K28Z038.datum646.exponent Elkies28.K28Z038.datum647.exponent Elkies28.K28Z038.datum648.exponent
    Elkies28.K28Z038.datum646.root Elkies28.K28Z038.datum647.root Elkies28.K28Z038.datum648.root
    86063 86064 86065
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum646 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum646 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum646 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum646 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum646 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86063, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum647 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum647 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum647 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum647 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum647 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86064, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum648 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum648 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum648 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum648 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum648 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86065, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148024) =
      [(86063, 2), (86064, 2), (86065, 2)])

/-- Fully split scalar CSR row 148025, above 1105607. -/
theorem row_148025 : ordinaryPi (FullData.A.row (148025 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1105607) := ⟨Elkies28.K28Z038.datum649.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148025 : Fin 149155) 1105607
    Elkies28.K28Z038.datum649.translatedRoot Elkies28.K28Z038.datum650.translatedRoot Elkies28.K28Z038.datum651.translatedRoot
    Elkies28.K28Z038.datum649.exponent Elkies28.K28Z038.datum650.exponent Elkies28.K28Z038.datum651.exponent
    Elkies28.K28Z038.datum649.root Elkies28.K28Z038.datum650.root Elkies28.K28Z038.datum651.root
    86066 86067 86068
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum649 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum649 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum649 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum649 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum649 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86066, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum650 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum650 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum650 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum650 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum650 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86067, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum651 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum651 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum651 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum651 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum651 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86068, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148025) =
      [(86066, 2), (86067, 2), (86068, 2)])

/-- Fully split scalar CSR row 148026, above 1105613. -/
theorem row_148026 : ordinaryPi (FullData.A.row (148026 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1105613) := ⟨Elkies28.K28Z038.datum652.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148026 : Fin 149155) 1105613
    Elkies28.K28Z038.datum652.translatedRoot Elkies28.K28Z038.datum653.translatedRoot Elkies28.K28Z038.datum654.translatedRoot
    Elkies28.K28Z038.datum652.exponent Elkies28.K28Z038.datum653.exponent Elkies28.K28Z038.datum654.exponent
    Elkies28.K28Z038.datum652.root Elkies28.K28Z038.datum653.root Elkies28.K28Z038.datum654.root
    86069 86070 86071
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum652 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum652 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum652 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum652 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum652 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86069, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum653 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum653 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum653 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum653 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum653 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum654 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum654 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum654 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum654 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum654 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86071, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148026) =
      [(86069, 2), (86070, 2), (86071, 2)])

/-- Fully split scalar CSR row 148027, above 1105847. -/
theorem row_148027 : ordinaryPi (FullData.A.row (148027 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1105847) := ⟨Elkies28.K28Z038.datum666.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148027 : Fin 149155) 1105847
    Elkies28.K28Z038.datum666.translatedRoot Elkies28.K28Z038.datum667.translatedRoot Elkies28.K28Z038.datum668.translatedRoot
    Elkies28.K28Z038.datum666.exponent Elkies28.K28Z038.datum667.exponent Elkies28.K28Z038.datum668.exponent
    Elkies28.K28Z038.datum666.root Elkies28.K28Z038.datum667.root Elkies28.K28Z038.datum668.root
    86083 86084 86085
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum666 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum666 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum666 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum666 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum666 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86083, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum667 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum667 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum667 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum667 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum667 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86084, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum668 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum668 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum668 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum668 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum668 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86085, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148027) =
      [(86083, 2), (86084, 2), (86085, 2)])

/-- Fully split scalar CSR row 148028, above 1105879. -/
theorem row_148028 : ordinaryPi (FullData.A.row (148028 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1105879) := ⟨Elkies28.K28Z038.datum671.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148028 : Fin 149155) 1105879
    Elkies28.K28Z038.datum671.translatedRoot Elkies28.K28Z038.datum672.translatedRoot Elkies28.K28Z038.datum673.translatedRoot
    Elkies28.K28Z038.datum671.exponent Elkies28.K28Z038.datum672.exponent Elkies28.K28Z038.datum673.exponent
    Elkies28.K28Z038.datum671.root Elkies28.K28Z038.datum672.root Elkies28.K28Z038.datum673.root
    86088 86089 86090
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum671 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum671 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum671 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum671 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum671 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86088, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum672 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum672 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum672 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum672 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum672 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86089, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum673 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum673 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum673 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum673 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum673 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86090, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148028) =
      [(86088, 2), (86089, 2), (86090, 2)])

/-- Fully split scalar CSR row 148029, above 1106101. -/
theorem row_148029 : ordinaryPi (FullData.A.row (148029 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1106101) := ⟨Elkies28.K28Z038.datum680.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148029 : Fin 149155) 1106101
    Elkies28.K28Z038.datum680.translatedRoot Elkies28.K28Z038.datum681.translatedRoot Elkies28.K28Z038.datum682.translatedRoot
    Elkies28.K28Z038.datum680.exponent Elkies28.K28Z038.datum681.exponent Elkies28.K28Z038.datum682.exponent
    Elkies28.K28Z038.datum680.root Elkies28.K28Z038.datum681.root Elkies28.K28Z038.datum682.root
    86097 86098 86099
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum680 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum680 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum680 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum680 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum680 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86097, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum681 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum681 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum681 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum681 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum681 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86098, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum682 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum682 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum682 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum682 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum682 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86099, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148029) =
      [(86097, 2), (86098, 2), (86099, 2)])

/-- Fully split scalar CSR row 148030, above 1106137. -/
theorem row_148030 : ordinaryPi (FullData.A.row (148030 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1106137) := ⟨Elkies28.K28Z038.datum684.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148030 : Fin 149155) 1106137
    Elkies28.K28Z038.datum684.translatedRoot Elkies28.K28Z038.datum685.translatedRoot Elkies28.K28Z038.datum686.translatedRoot
    Elkies28.K28Z038.datum684.exponent Elkies28.K28Z038.datum685.exponent Elkies28.K28Z038.datum686.exponent
    Elkies28.K28Z038.datum684.root Elkies28.K28Z038.datum685.root Elkies28.K28Z038.datum686.root
    86101 86102 86103
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum684 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum684 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum684 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum684 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum684 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86101, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum685 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum685 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum685 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum685 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum685 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum686 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum686 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum686 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum686 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum686 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86103, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148030) =
      [(86101, 2), (86102, 2), (86103, 2)])

/-- Fully split scalar CSR row 148031, above 1106179. -/
theorem row_148031 : ordinaryPi (FullData.A.row (148031 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1106179) := ⟨Elkies28.K28Z038.datum689.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148031 : Fin 149155) 1106179
    Elkies28.K28Z038.datum689.translatedRoot Elkies28.K28Z038.datum690.translatedRoot Elkies28.K28Z038.datum691.translatedRoot
    Elkies28.K28Z038.datum689.exponent Elkies28.K28Z038.datum690.exponent Elkies28.K28Z038.datum691.exponent
    Elkies28.K28Z038.datum689.root Elkies28.K28Z038.datum690.root Elkies28.K28Z038.datum691.root
    86106 86107 86108
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum689 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum689 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum689 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum689 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum689 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86106, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum690 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum690 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum690 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum690 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum690 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86107, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum691 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum691 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum691 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum691 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum691 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86108, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148031) =
      [(86106, 2), (86107, 2), (86108, 2)])

/-- Fully split scalar CSR row 148032, above 1106243. -/
theorem row_148032 : ordinaryPi (FullData.A.row (148032 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1106243) := ⟨Elkies28.K28Z038.datum696.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148032 : Fin 149155) 1106243
    Elkies28.K28Z038.datum696.translatedRoot Elkies28.K28Z038.datum697.translatedRoot Elkies28.K28Z038.datum698.translatedRoot
    Elkies28.K28Z038.datum696.exponent Elkies28.K28Z038.datum697.exponent Elkies28.K28Z038.datum698.exponent
    Elkies28.K28Z038.datum696.root Elkies28.K28Z038.datum697.root Elkies28.K28Z038.datum698.root
    86113 86114 86115
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum696 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum696 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum696 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum696 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum696 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86113, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum697 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum697 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum697 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum697 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum697 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86114, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum698 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum698 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum698 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum698 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum698 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86115, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148032) =
      [(86113, 2), (86114, 2), (86115, 2)])

/-- Fully split scalar CSR row 148033, above 1106267. -/
theorem row_148033 : ordinaryPi (FullData.A.row (148033 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1106267) := ⟨Elkies28.K28Z038.datum701.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148033 : Fin 149155) 1106267
    Elkies28.K28Z038.datum701.translatedRoot Elkies28.K28Z038.datum702.translatedRoot Elkies28.K28Z038.datum703.translatedRoot
    Elkies28.K28Z038.datum701.exponent Elkies28.K28Z038.datum702.exponent Elkies28.K28Z038.datum703.exponent
    Elkies28.K28Z038.datum701.root Elkies28.K28Z038.datum702.root Elkies28.K28Z038.datum703.root
    86118 86119 86120
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum701 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum701 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum701 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum701 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum701 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86118, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum702 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum702 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum702 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum702 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum702 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86119, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum703 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum703 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum703 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum703 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum703 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86120, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148033) =
      [(86118, 2), (86119, 2), (86120, 2)])

/-- Fully split scalar CSR row 148034, above 1106381. -/
theorem row_148034 : ordinaryPi (FullData.A.row (148034 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1106381) := ⟨Elkies28.K28Z038.datum706.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148034 : Fin 149155) 1106381
    Elkies28.K28Z038.datum706.translatedRoot Elkies28.K28Z038.datum707.translatedRoot Elkies28.K28Z038.datum708.translatedRoot
    Elkies28.K28Z038.datum706.exponent Elkies28.K28Z038.datum707.exponent Elkies28.K28Z038.datum708.exponent
    Elkies28.K28Z038.datum706.root Elkies28.K28Z038.datum707.root Elkies28.K28Z038.datum708.root
    86123 86124 86125
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum706 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum706 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum706 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum706 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum706 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86123, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum707 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum707 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum707 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum707 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum707 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86124, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum708 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum708 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum708 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum708 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum708 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86125, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148034) =
      [(86123, 2), (86124, 2), (86125, 2)])

/-- Fully split scalar CSR row 148035, above 1106419. -/
theorem row_148035 : ordinaryPi (FullData.A.row (148035 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1106419) := ⟨Elkies28.K28Z038.datum711.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148035 : Fin 149155) 1106419
    Elkies28.K28Z038.datum711.translatedRoot Elkies28.K28Z038.datum712.translatedRoot Elkies28.K28Z038.datum713.translatedRoot
    Elkies28.K28Z038.datum711.exponent Elkies28.K28Z038.datum712.exponent Elkies28.K28Z038.datum713.exponent
    Elkies28.K28Z038.datum711.root Elkies28.K28Z038.datum712.root Elkies28.K28Z038.datum713.root
    86128 86129 86130
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum711 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum711 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum711 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum711 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum711 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86128, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum712 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum712 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum712 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum712 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum712 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86129, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum713 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum713 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum713 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum713 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum713 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86130, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148035) =
      [(86128, 2), (86129, 2), (86130, 2)])

/-- Fully split scalar CSR row 148036, above 1106447. -/
theorem row_148036 : ordinaryPi (FullData.A.row (148036 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1106447) := ⟨Elkies28.K28Z038.datum715.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148036 : Fin 149155) 1106447
    Elkies28.K28Z038.datum715.translatedRoot Elkies28.K28Z038.datum716.translatedRoot Elkies28.K28Z038.datum717.translatedRoot
    Elkies28.K28Z038.datum715.exponent Elkies28.K28Z038.datum716.exponent Elkies28.K28Z038.datum717.exponent
    Elkies28.K28Z038.datum715.root Elkies28.K28Z038.datum716.root Elkies28.K28Z038.datum717.root
    86132 86133 86134
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum715 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum715 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum715 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum715 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum715 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86132, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum716 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum716 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum716 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum716 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum716 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86133, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum717 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum717 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum717 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum717 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum717 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86134, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148036) =
      [(86132, 2), (86133, 2), (86134, 2)])

/-- Fully split scalar CSR row 148037, above 1106477. -/
theorem row_148037 : ordinaryPi (FullData.A.row (148037 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1106477) := ⟨Elkies28.K28Z038.datum718.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148037 : Fin 149155) 1106477
    Elkies28.K28Z038.datum718.translatedRoot Elkies28.K28Z038.datum719.translatedRoot Elkies28.K28Z038.datum720.translatedRoot
    Elkies28.K28Z038.datum718.exponent Elkies28.K28Z038.datum719.exponent Elkies28.K28Z038.datum720.exponent
    Elkies28.K28Z038.datum718.root Elkies28.K28Z038.datum719.root Elkies28.K28Z038.datum720.root
    86135 86136 86137
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum718 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum718 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum718 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum718 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum718 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86135, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum719 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum719 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum719 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum719 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum719 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86136, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum720 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum720 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum720 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum720 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum720 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86137, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148037) =
      [(86135, 2), (86136, 2), (86137, 2)])

/-- Fully split scalar CSR row 148038, above 1106491. -/
theorem row_148038 : ordinaryPi (FullData.A.row (148038 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1106491) := ⟨Elkies28.K28Z038.datum721.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148038 : Fin 149155) 1106491
    Elkies28.K28Z038.datum721.translatedRoot Elkies28.K28Z038.datum722.translatedRoot Elkies28.K28Z038.datum723.translatedRoot
    Elkies28.K28Z038.datum721.exponent Elkies28.K28Z038.datum722.exponent Elkies28.K28Z038.datum723.exponent
    Elkies28.K28Z038.datum721.root Elkies28.K28Z038.datum722.root Elkies28.K28Z038.datum723.root
    86138 86139 86140
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum721 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum721 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum721 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum721 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum721 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86138, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum722 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum722 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum722 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum722 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum722 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86139, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum723 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum723 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum723 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum723 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum723 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86140, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148038) =
      [(86138, 2), (86139, 2), (86140, 2)])

/-- Fully split scalar CSR row 148039, above 1106527. -/
theorem row_148039 : ordinaryPi (FullData.A.row (148039 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1106527) := ⟨Elkies28.K28Z038.datum724.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148039 : Fin 149155) 1106527
    Elkies28.K28Z038.datum724.translatedRoot Elkies28.K28Z038.datum725.translatedRoot Elkies28.K28Z038.datum726.translatedRoot
    Elkies28.K28Z038.datum724.exponent Elkies28.K28Z038.datum725.exponent Elkies28.K28Z038.datum726.exponent
    Elkies28.K28Z038.datum724.root Elkies28.K28Z038.datum725.root Elkies28.K28Z038.datum726.root
    86141 86142 86143
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum724 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum724 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum724 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum724 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum724 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86141, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum725 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum725 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum725 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum725 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum725 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86142, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum726 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum726 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum726 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum726 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum726 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86143, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148039) =
      [(86141, 2), (86142, 2), (86143, 2)])

/-- Fully split scalar CSR row 148040, above 1106569. -/
theorem row_148040 : ordinaryPi (FullData.A.row (148040 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1106569) := ⟨Elkies28.K28Z038.datum730.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148040 : Fin 149155) 1106569
    Elkies28.K28Z038.datum730.translatedRoot Elkies28.K28Z038.datum731.translatedRoot Elkies28.K28Z038.datum732.translatedRoot
    Elkies28.K28Z038.datum730.exponent Elkies28.K28Z038.datum731.exponent Elkies28.K28Z038.datum732.exponent
    Elkies28.K28Z038.datum730.root Elkies28.K28Z038.datum731.root Elkies28.K28Z038.datum732.root
    86147 86148 86149
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum730 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum730 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum730 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum730 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum730 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86147, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum731 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum731 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum731 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum731 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum731 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86148, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum732 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum732 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum732 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum732 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum732 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86149, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148040) =
      [(86147, 2), (86148, 2), (86149, 2)])

/-- Fully split scalar CSR row 148041, above 1106621. -/
theorem row_148041 : ordinaryPi (FullData.A.row (148041 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1106621) := ⟨Elkies28.K28Z038.datum734.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148041 : Fin 149155) 1106621
    Elkies28.K28Z038.datum734.translatedRoot Elkies28.K28Z038.datum735.translatedRoot Elkies28.K28Z038.datum736.translatedRoot
    Elkies28.K28Z038.datum734.exponent Elkies28.K28Z038.datum735.exponent Elkies28.K28Z038.datum736.exponent
    Elkies28.K28Z038.datum734.root Elkies28.K28Z038.datum735.root Elkies28.K28Z038.datum736.root
    86151 86152 86153
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum734 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum734 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum734 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum734 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum734 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86151, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum735 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum735 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum735 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum735 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum735 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86152, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum736 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum736 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum736 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum736 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum736 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86153, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148041) =
      [(86151, 2), (86152, 2), (86153, 2)])

/-- Fully split scalar CSR row 148042, above 1106687. -/
theorem row_148042 : ordinaryPi (FullData.A.row (148042 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1106687) := ⟨Elkies28.K28Z038.datum740.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148042 : Fin 149155) 1106687
    Elkies28.K28Z038.datum740.translatedRoot Elkies28.K28Z038.datum741.translatedRoot Elkies28.K28Z038.datum742.translatedRoot
    Elkies28.K28Z038.datum740.exponent Elkies28.K28Z038.datum741.exponent Elkies28.K28Z038.datum742.exponent
    Elkies28.K28Z038.datum740.root Elkies28.K28Z038.datum741.root Elkies28.K28Z038.datum742.root
    86157 86158 86159
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum740 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum740 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum740 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum740 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum740 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86157, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum741 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum741 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum741 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum741 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum741 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86158, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum742 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum742 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum742 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum742 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum742 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86159, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148042) =
      [(86157, 2), (86158, 2), (86159, 2)])

/-- Fully split scalar CSR row 148043, above 1106689. -/
theorem row_148043 : ordinaryPi (FullData.A.row (148043 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1106689) := ⟨Elkies28.K28Z038.datum743.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148043 : Fin 149155) 1106689
    Elkies28.K28Z038.datum743.translatedRoot Elkies28.K28Z038.datum744.translatedRoot Elkies28.K28Z038.datum745.translatedRoot
    Elkies28.K28Z038.datum743.exponent Elkies28.K28Z038.datum744.exponent Elkies28.K28Z038.datum745.exponent
    Elkies28.K28Z038.datum743.root Elkies28.K28Z038.datum744.root Elkies28.K28Z038.datum745.root
    86160 86161 86162
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum743 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum743 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum743 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum743 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum743 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86160, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum744 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum744 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum744 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum744 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum744 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum745 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum745 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum745 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum745 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum745 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86162, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148043) =
      [(86160, 2), (86161, 2), (86162, 2)])

/-- Fully split scalar CSR row 148044, above 1106909. -/
theorem row_148044 : ordinaryPi (FullData.A.row (148044 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1106909) := ⟨Elkies28.K28Z038.datum758.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148044 : Fin 149155) 1106909
    Elkies28.K28Z038.datum758.translatedRoot Elkies28.K28Z038.datum759.translatedRoot Elkies28.K28Z038.datum760.translatedRoot
    Elkies28.K28Z038.datum758.exponent Elkies28.K28Z038.datum759.exponent Elkies28.K28Z038.datum760.exponent
    Elkies28.K28Z038.datum758.root Elkies28.K28Z038.datum759.root Elkies28.K28Z038.datum760.root
    86175 86176 86177
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum758 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum758 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum758 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum758 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum758 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86175, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum759 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum759 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum759 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum759 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum759 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86176, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum760 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum760 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum760 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum760 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum760 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86177, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148044) =
      [(86175, 2), (86176, 2), (86177, 2)])

/-- Fully split scalar CSR row 148045, above 1107157. -/
theorem row_148045 : ordinaryPi (FullData.A.row (148045 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1107157) := ⟨Elkies28.K28Z038.datum775.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148045 : Fin 149155) 1107157
    Elkies28.K28Z038.datum775.translatedRoot Elkies28.K28Z038.datum776.translatedRoot Elkies28.K28Z038.datum777.translatedRoot
    Elkies28.K28Z038.datum775.exponent Elkies28.K28Z038.datum776.exponent Elkies28.K28Z038.datum777.exponent
    Elkies28.K28Z038.datum775.root Elkies28.K28Z038.datum776.root Elkies28.K28Z038.datum777.root
    86192 86193 86194
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum775 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum775 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum775 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum775 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum775 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86192, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum776 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum776 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum776 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum776 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum776 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86193, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum777 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum777 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum777 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum777 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum777 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86194, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148045) =
      [(86192, 2), (86193, 2), (86194, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
