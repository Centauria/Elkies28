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
/-- Fully split scalar CSR row 136446, above 184081. -/
theorem row_136446 : ordinaryPi (FullData.A.row (136446 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 184081) := ⟨Elkies28.K28R083.datum129.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136446 : Fin 149155) 184081
    Elkies28.K28R083.datum129.translatedRoot Elkies28.K28R083.datum130.translatedRoot Elkies28.K28R083.datum131.translatedRoot
    Elkies28.K28R083.datum129.exponent Elkies28.K28R083.datum130.exponent Elkies28.K28R083.datum131.exponent
    Elkies28.K28R083.datum129.root Elkies28.K28R083.datum130.root Elkies28.K28R083.datum131.root
    16746 16747 16748
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum129 ∈ Elkies28.K28C083.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum129 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum129 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R083.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16746, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum130 ∈ Elkies28.K28C083.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum130 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum130 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R083.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16747, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum131 ∈ Elkies28.K28C083.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum131 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum131 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R083.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16748, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136446) =
      [(16746, 2), (16747, 2), (16748, 2)])

/-- Fully split scalar CSR row 136447, above 184279. -/
theorem row_136447 : ordinaryPi (FullData.A.row (136447 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 184279) := ⟨Elkies28.K28R083.datum138.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136447 : Fin 149155) 184279
    Elkies28.K28R083.datum138.translatedRoot Elkies28.K28R083.datum139.translatedRoot Elkies28.K28R083.datum140.translatedRoot
    Elkies28.K28R083.datum138.exponent Elkies28.K28R083.datum139.exponent Elkies28.K28R083.datum140.exponent
    Elkies28.K28R083.datum138.root Elkies28.K28R083.datum139.root Elkies28.K28R083.datum140.root
    16755 16756 16757
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum138 ∈ Elkies28.K28C083.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum138 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum138 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R083.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16755, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum139 ∈ Elkies28.K28C083.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum139 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum139 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R083.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16756, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum140 ∈ Elkies28.K28C083.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum140 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum140 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R083.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16757, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136447) =
      [(16755, 2), (16756, 2), (16757, 2)])

/-- Fully split scalar CSR row 136448, above 184351. -/
theorem row_136448 : ordinaryPi (FullData.A.row (136448 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 184351) := ⟨Elkies28.K28R083.datum143.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136448 : Fin 149155) 184351
    Elkies28.K28R083.datum143.translatedRoot Elkies28.K28R083.datum144.translatedRoot Elkies28.K28R083.datum145.translatedRoot
    Elkies28.K28R083.datum143.exponent Elkies28.K28R083.datum144.exponent Elkies28.K28R083.datum145.exponent
    Elkies28.K28R083.datum143.root Elkies28.K28R083.datum144.root Elkies28.K28R083.datum145.root
    16760 16761 16762
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum143 ∈ Elkies28.K28C083.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum143 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum143 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R083.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16760, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum144 ∈ Elkies28.K28C083.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum144 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum144 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R083.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16761, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum145 ∈ Elkies28.K28C083.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum145 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum145 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R083.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16762, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136448) =
      [(16760, 2), (16761, 2), (16762, 2)])

/-- Fully split scalar CSR row 136449, above 184463. -/
theorem row_136449 : ordinaryPi (FullData.A.row (136449 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 184463) := ⟨Elkies28.K28R083.datum149.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136449 : Fin 149155) 184463
    Elkies28.K28R083.datum149.translatedRoot Elkies28.K28R083.datum150.translatedRoot Elkies28.K28R083.datum151.translatedRoot
    Elkies28.K28R083.datum149.exponent Elkies28.K28R083.datum150.exponent Elkies28.K28R083.datum151.exponent
    Elkies28.K28R083.datum149.root Elkies28.K28R083.datum150.root Elkies28.K28R083.datum151.root
    16766 16767 16768
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum149 ∈ Elkies28.K28C083.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum149 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum149 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R083.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16766, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum150 ∈ Elkies28.K28C083.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum150 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum150 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R083.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16767, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum151 ∈ Elkies28.K28C083.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum151 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum151 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R083.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16768, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136449) =
      [(16766, 2), (16767, 2), (16768, 2)])

/-- Fully split scalar CSR row 136450, above 184477. -/
theorem row_136450 : ordinaryPi (FullData.A.row (136450 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 184477) := ⟨Elkies28.K28R083.datum152.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136450 : Fin 149155) 184477
    Elkies28.K28R083.datum152.translatedRoot Elkies28.K28R083.datum153.translatedRoot Elkies28.K28R083.datum154.translatedRoot
    Elkies28.K28R083.datum152.exponent Elkies28.K28R083.datum153.exponent Elkies28.K28R083.datum154.exponent
    Elkies28.K28R083.datum152.root Elkies28.K28R083.datum153.root Elkies28.K28R083.datum154.root
    16769 16770 16771
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum152 ∈ Elkies28.K28C083.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum152 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum152 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R083.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16769, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum153 ∈ Elkies28.K28C083.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum153 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum153 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R083.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16770, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum154 ∈ Elkies28.K28C083.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum154 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum154 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R083.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16771, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136450) =
      [(16769, 2), (16770, 2), (16771, 2)])

/-- Fully split scalar CSR row 136451, above 184571. -/
theorem row_136451 : ordinaryPi (FullData.A.row (136451 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 184571) := ⟨Elkies28.K28R083.datum160.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136451 : Fin 149155) 184571
    Elkies28.K28R083.datum160.translatedRoot Elkies28.K28R083.datum161.translatedRoot Elkies28.K28R083.datum162.translatedRoot
    Elkies28.K28R083.datum160.exponent Elkies28.K28R083.datum161.exponent Elkies28.K28R083.datum162.exponent
    Elkies28.K28R083.datum160.root Elkies28.K28R083.datum161.root Elkies28.K28R083.datum162.root
    16777 16778 16779
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum160 ∈ Elkies28.K28C083.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum160 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum160 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R083.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16777, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum161 ∈ Elkies28.K28C083.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum161 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum161 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R083.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16778, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum162 ∈ Elkies28.K28C083.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum162 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum162 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R083.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16779, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136451) =
      [(16777, 2), (16778, 2), (16779, 2)])

/-- Fully split scalar CSR row 136452, above 184703. -/
theorem row_136452 : ordinaryPi (FullData.A.row (136452 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 184703) := ⟨Elkies28.K28R083.datum171.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136452 : Fin 149155) 184703
    Elkies28.K28R083.datum171.translatedRoot Elkies28.K28R083.datum172.translatedRoot Elkies28.K28R083.datum173.translatedRoot
    Elkies28.K28R083.datum171.exponent Elkies28.K28R083.datum172.exponent Elkies28.K28R083.datum173.exponent
    Elkies28.K28R083.datum171.root Elkies28.K28R083.datum172.root Elkies28.K28R083.datum173.root
    16788 16789 16790
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum171 ∈ Elkies28.K28C083.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum171 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum171 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R083.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16788, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum172 ∈ Elkies28.K28C083.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum172 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum172 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R083.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16789, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum173 ∈ Elkies28.K28C083.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum173 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum173 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R083.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16790, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136452) =
      [(16788, 2), (16789, 2), (16790, 2)])

/-- Fully split scalar CSR row 136453, above 184711. -/
theorem row_136453 : ordinaryPi (FullData.A.row (136453 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 184711) := ⟨Elkies28.K28R083.datum174.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136453 : Fin 149155) 184711
    Elkies28.K28R083.datum174.translatedRoot Elkies28.K28R083.datum175.translatedRoot Elkies28.K28R083.datum176.translatedRoot
    Elkies28.K28R083.datum174.exponent Elkies28.K28R083.datum175.exponent Elkies28.K28R083.datum176.exponent
    Elkies28.K28R083.datum174.root Elkies28.K28R083.datum175.root Elkies28.K28R083.datum176.root
    16791 16792 16793
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum174 ∈ Elkies28.K28C083.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum174 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum174 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R083.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16791, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum175 ∈ Elkies28.K28C083.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum175 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum175 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R083.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16792, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum176 ∈ Elkies28.K28C083.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum176 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum176 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R083.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16793, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136453) =
      [(16791, 2), (16792, 2), (16793, 2)])

/-- Fully split scalar CSR row 136454, above 184823. -/
theorem row_136454 : ordinaryPi (FullData.A.row (136454 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 184823) := ⟨Elkies28.K28R083.datum182.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136454 : Fin 149155) 184823
    Elkies28.K28R083.datum182.translatedRoot Elkies28.K28R083.datum183.translatedRoot Elkies28.K28R083.datum184.translatedRoot
    Elkies28.K28R083.datum182.exponent Elkies28.K28R083.datum183.exponent Elkies28.K28R083.datum184.exponent
    Elkies28.K28R083.datum182.root Elkies28.K28R083.datum183.root Elkies28.K28R083.datum184.root
    16799 16800 16801
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum182 ∈ Elkies28.K28C083.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum182 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum182 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R083.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16799, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum183 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum183 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum183 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R083.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16800, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum184 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum184 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum184 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R083.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16801, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136454) =
      [(16799, 2), (16800, 2), (16801, 2)])

/-- Fully split scalar CSR row 136455, above 184843. -/
theorem row_136455 : ordinaryPi (FullData.A.row (136455 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 184843) := ⟨Elkies28.K28R083.datum187.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136455 : Fin 149155) 184843
    Elkies28.K28R083.datum187.translatedRoot Elkies28.K28R083.datum188.translatedRoot Elkies28.K28R083.datum189.translatedRoot
    Elkies28.K28R083.datum187.exponent Elkies28.K28R083.datum188.exponent Elkies28.K28R083.datum189.exponent
    Elkies28.K28R083.datum187.root Elkies28.K28R083.datum188.root Elkies28.K28R083.datum189.root
    16804 16805 16806
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum187 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum187 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum187 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R083.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16804, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum188 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum188 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum188 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R083.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16805, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum189 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum189 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum189 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R083.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16806, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136455) =
      [(16804, 2), (16805, 2), (16806, 2)])

/-- Fully split scalar CSR row 136456, above 184879. -/
theorem row_136456 : ordinaryPi (FullData.A.row (136456 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 184879) := ⟨Elkies28.K28R083.datum190.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136456 : Fin 149155) 184879
    Elkies28.K28R083.datum190.translatedRoot Elkies28.K28R083.datum191.translatedRoot Elkies28.K28R083.datum192.translatedRoot
    Elkies28.K28R083.datum190.exponent Elkies28.K28R083.datum191.exponent Elkies28.K28R083.datum192.exponent
    Elkies28.K28R083.datum190.root Elkies28.K28R083.datum191.root Elkies28.K28R083.datum192.root
    16807 16808 16809
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum190 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum190 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum190 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R083.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16807, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum191 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum191 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum191 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R083.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16808, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum192 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum192 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum192 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R083.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16809, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136456) =
      [(16807, 2), (16808, 2), (16809, 2)])

/-- Fully split scalar CSR row 136457, above 184997. -/
theorem row_136457 : ordinaryPi (FullData.A.row (136457 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 184997) := ⟨Elkies28.K28R083.datum199.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136457 : Fin 149155) 184997
    Elkies28.K28R083.datum199.translatedRoot Elkies28.K28R084.datum000.translatedRoot Elkies28.K28R084.datum001.translatedRoot
    Elkies28.K28R083.datum199.exponent Elkies28.K28R084.datum000.exponent Elkies28.K28R084.datum001.exponent
    Elkies28.K28R083.datum199.root Elkies28.K28R084.datum000.root Elkies28.K28R084.datum001.root
    16816 16817 16818
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum199 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum199 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum199 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R083.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16816, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum000 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum000 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum000 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16817, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum001 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum001 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum001 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16818, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136457) =
      [(16816, 2), (16817, 2), (16818, 2)])

/-- Fully split scalar CSR row 136458, above 185057. -/
theorem row_136458 : ordinaryPi (FullData.A.row (136458 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 185057) := ⟨Elkies28.K28R084.datum004.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136458 : Fin 149155) 185057
    Elkies28.K28R084.datum004.translatedRoot Elkies28.K28R084.datum005.translatedRoot Elkies28.K28R084.datum006.translatedRoot
    Elkies28.K28R084.datum004.exponent Elkies28.K28R084.datum005.exponent Elkies28.K28R084.datum006.exponent
    Elkies28.K28R084.datum004.root Elkies28.K28R084.datum005.root Elkies28.K28R084.datum006.root
    16821 16822 16823
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum004 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum004 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum004 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16821, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum005 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum005 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum005 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16822, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum006 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum006 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum006 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16823, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136458) =
      [(16821, 2), (16822, 2), (16823, 2)])

/-- Fully split scalar CSR row 136459, above 185149. -/
theorem row_136459 : ordinaryPi (FullData.A.row (136459 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 185149) := ⟨Elkies28.K28R084.datum011.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136459 : Fin 149155) 185149
    Elkies28.K28R084.datum011.translatedRoot Elkies28.K28R084.datum012.translatedRoot Elkies28.K28R084.datum013.translatedRoot
    Elkies28.K28R084.datum011.exponent Elkies28.K28R084.datum012.exponent Elkies28.K28R084.datum013.exponent
    Elkies28.K28R084.datum011.root Elkies28.K28R084.datum012.root Elkies28.K28R084.datum013.root
    16828 16829 16830
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum011 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum011 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum011 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16828, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum012 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum012 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum012 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16829, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum013 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum013 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum013 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16830, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136459) =
      [(16828, 2), (16829, 2), (16830, 2)])

/-- Fully split scalar CSR row 136460, above 185183. -/
theorem row_136460 : ordinaryPi (FullData.A.row (136460 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 185183) := ⟨Elkies28.K28R084.datum017.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136460 : Fin 149155) 185183
    Elkies28.K28R084.datum017.translatedRoot Elkies28.K28R084.datum018.translatedRoot Elkies28.K28R084.datum019.translatedRoot
    Elkies28.K28R084.datum017.exponent Elkies28.K28R084.datum018.exponent Elkies28.K28R084.datum019.exponent
    Elkies28.K28R084.datum017.root Elkies28.K28R084.datum018.root Elkies28.K28R084.datum019.root
    16834 16835 16836
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum017 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum017 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum017 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16834, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum018 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum018 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum018 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16835, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum019 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum019 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum019 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16836, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136460) =
      [(16834, 2), (16835, 2), (16836, 2)])

/-- Fully split scalar CSR row 136461, above 185309. -/
theorem row_136461 : ordinaryPi (FullData.A.row (136461 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 185309) := ⟨Elkies28.K28R084.datum024.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136461 : Fin 149155) 185309
    Elkies28.K28R084.datum024.translatedRoot Elkies28.K28R084.datum025.translatedRoot Elkies28.K28R084.datum026.translatedRoot
    Elkies28.K28R084.datum024.exponent Elkies28.K28R084.datum025.exponent Elkies28.K28R084.datum026.exponent
    Elkies28.K28R084.datum024.root Elkies28.K28R084.datum025.root Elkies28.K28R084.datum026.root
    16841 16842 16843
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum024 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum024 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum024 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16841, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum025 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum025 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum025 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16842, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum026 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum026 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum026 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16843, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136461) =
      [(16841, 2), (16842, 2), (16843, 2)])

/-- Fully split scalar CSR row 136462, above 185323. -/
theorem row_136462 : ordinaryPi (FullData.A.row (136462 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 185323) := ⟨Elkies28.K28R084.datum027.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136462 : Fin 149155) 185323
    Elkies28.K28R084.datum027.translatedRoot Elkies28.K28R084.datum028.translatedRoot Elkies28.K28R084.datum029.translatedRoot
    Elkies28.K28R084.datum027.exponent Elkies28.K28R084.datum028.exponent Elkies28.K28R084.datum029.exponent
    Elkies28.K28R084.datum027.root Elkies28.K28R084.datum028.root Elkies28.K28R084.datum029.root
    16844 16845 16846
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum027 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum027 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum027 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16844, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum028 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum028 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum028 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16845, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum029 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum029 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum029 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16846, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136462) =
      [(16844, 2), (16845, 2), (16846, 2)])

/-- Fully split scalar CSR row 136463, above 185467. -/
theorem row_136463 : ordinaryPi (FullData.A.row (136463 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 185467) := ⟨Elkies28.K28R084.datum036.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136463 : Fin 149155) 185467
    Elkies28.K28R084.datum036.translatedRoot Elkies28.K28R084.datum037.translatedRoot Elkies28.K28R084.datum038.translatedRoot
    Elkies28.K28R084.datum036.exponent Elkies28.K28R084.datum037.exponent Elkies28.K28R084.datum038.exponent
    Elkies28.K28R084.datum036.root Elkies28.K28R084.datum037.root Elkies28.K28R084.datum038.root
    16853 16854 16855
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum036 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum036 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum036 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16853, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum037 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum037 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum037 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16854, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum038 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum038 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum038 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16855, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136463) =
      [(16853, 2), (16854, 2), (16855, 2)])

/-- Fully split scalar CSR row 136464, above 185483. -/
theorem row_136464 : ordinaryPi (FullData.A.row (136464 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 185483) := ⟨Elkies28.K28R084.datum040.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136464 : Fin 149155) 185483
    Elkies28.K28R084.datum040.translatedRoot Elkies28.K28R084.datum041.translatedRoot Elkies28.K28R084.datum042.translatedRoot
    Elkies28.K28R084.datum040.exponent Elkies28.K28R084.datum041.exponent Elkies28.K28R084.datum042.exponent
    Elkies28.K28R084.datum040.root Elkies28.K28R084.datum041.root Elkies28.K28R084.datum042.root
    16857 16858 16859
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum040 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum040 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum040 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16857, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum041 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum041 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum041 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum042 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum042 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum042 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16859, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136464) =
      [(16857, 2), (16858, 2), (16859, 2)])

/-- Fully split scalar CSR row 136465, above 185491. -/
theorem row_136465 : ordinaryPi (FullData.A.row (136465 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 185491) := ⟨Elkies28.K28R084.datum043.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136465 : Fin 149155) 185491
    Elkies28.K28R084.datum043.translatedRoot Elkies28.K28R084.datum044.translatedRoot Elkies28.K28R084.datum045.translatedRoot
    Elkies28.K28R084.datum043.exponent Elkies28.K28R084.datum044.exponent Elkies28.K28R084.datum045.exponent
    Elkies28.K28R084.datum043.root Elkies28.K28R084.datum044.root Elkies28.K28R084.datum045.root
    16860 16861 16862
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum043 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum043 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum043 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16860, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum044 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum044 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum044 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16861, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum045 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum045 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum045 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16862, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136465) =
      [(16860, 2), (16861, 2), (16862, 2)])

/-- Fully split scalar CSR row 136466, above 185519. -/
theorem row_136466 : ordinaryPi (FullData.A.row (136466 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 185519) := ⟨Elkies28.K28R084.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136466 : Fin 149155) 185519
    Elkies28.K28R084.datum046.translatedRoot Elkies28.K28R084.datum047.translatedRoot Elkies28.K28R084.datum048.translatedRoot
    Elkies28.K28R084.datum046.exponent Elkies28.K28R084.datum047.exponent Elkies28.K28R084.datum048.exponent
    Elkies28.K28R084.datum046.root Elkies28.K28R084.datum047.root Elkies28.K28R084.datum048.root
    16863 16864 16865
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum046 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum046 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum046 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16863, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum047 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum047 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum047 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16864, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum048 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum048 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum048 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16865, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136466) =
      [(16863, 2), (16864, 2), (16865, 2)])

/-- Fully split scalar CSR row 136467, above 185567. -/
theorem row_136467 : ordinaryPi (FullData.A.row (136467 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 185567) := ⟨Elkies28.K28R084.datum053.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136467 : Fin 149155) 185567
    Elkies28.K28R084.datum053.translatedRoot Elkies28.K28R084.datum054.translatedRoot Elkies28.K28R084.datum055.translatedRoot
    Elkies28.K28R084.datum053.exponent Elkies28.K28R084.datum054.exponent Elkies28.K28R084.datum055.exponent
    Elkies28.K28R084.datum053.root Elkies28.K28R084.datum054.root Elkies28.K28R084.datum055.root
    16870 16871 16872
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum053 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum053 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum053 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16870, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum054 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum054 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum054 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16871, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum055 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum055 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum055 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16872, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136467) =
      [(16870, 2), (16871, 2), (16872, 2)])

/-- Fully split scalar CSR row 136468, above 185569. -/
theorem row_136468 : ordinaryPi (FullData.A.row (136468 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 185569) := ⟨Elkies28.K28R084.datum056.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136468 : Fin 149155) 185569
    Elkies28.K28R084.datum056.translatedRoot Elkies28.K28R084.datum057.translatedRoot Elkies28.K28R084.datum058.translatedRoot
    Elkies28.K28R084.datum056.exponent Elkies28.K28R084.datum057.exponent Elkies28.K28R084.datum058.exponent
    Elkies28.K28R084.datum056.root Elkies28.K28R084.datum057.root Elkies28.K28R084.datum058.root
    16873 16874 16875
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum056 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum056 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum056 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16873, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum057 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum057 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum057 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16874, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum058 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum058 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum058 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16875, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136468) =
      [(16873, 2), (16874, 2), (16875, 2)])

/-- Fully split scalar CSR row 136469, above 185767. -/
theorem row_136469 : ordinaryPi (FullData.A.row (136469 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 185767) := ⟨Elkies28.K28R084.datum071.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136469 : Fin 149155) 185767
    Elkies28.K28R084.datum071.translatedRoot Elkies28.K28R084.datum072.translatedRoot Elkies28.K28R084.datum073.translatedRoot
    Elkies28.K28R084.datum071.exponent Elkies28.K28R084.datum072.exponent Elkies28.K28R084.datum073.exponent
    Elkies28.K28R084.datum071.root Elkies28.K28R084.datum072.root Elkies28.K28R084.datum073.root
    16888 16889 16890
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum071 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum071 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum071 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16888, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum072 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum072 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum072 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16889, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum073 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum073 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum073 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16890, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136469) =
      [(16888, 2), (16889, 2), (16890, 2)])

/-- Fully split scalar CSR row 136470, above 185797. -/
theorem row_136470 : ordinaryPi (FullData.A.row (136470 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 185797) := ⟨Elkies28.K28R084.datum074.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136470 : Fin 149155) 185797
    Elkies28.K28R084.datum074.translatedRoot Elkies28.K28R084.datum075.translatedRoot Elkies28.K28R084.datum076.translatedRoot
    Elkies28.K28R084.datum074.exponent Elkies28.K28R084.datum075.exponent Elkies28.K28R084.datum076.exponent
    Elkies28.K28R084.datum074.root Elkies28.K28R084.datum075.root Elkies28.K28R084.datum076.root
    16891 16892 16893
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum074 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum074 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum074 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16891, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum075 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum075 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum075 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16892, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum076 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum076 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum076 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16893, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136470) =
      [(16891, 2), (16892, 2), (16893, 2)])

/-- Fully split scalar CSR row 136471, above 185903. -/
theorem row_136471 : ordinaryPi (FullData.A.row (136471 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 185903) := ⟨Elkies28.K28R084.datum083.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136471 : Fin 149155) 185903
    Elkies28.K28R084.datum083.translatedRoot Elkies28.K28R084.datum084.translatedRoot Elkies28.K28R084.datum085.translatedRoot
    Elkies28.K28R084.datum083.exponent Elkies28.K28R084.datum084.exponent Elkies28.K28R084.datum085.exponent
    Elkies28.K28R084.datum083.root Elkies28.K28R084.datum084.root Elkies28.K28R084.datum085.root
    16900 16901 16902
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum083 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum083 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum083 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16900, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum084 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum084 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum084 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16901, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum085 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum085 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum085 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16902, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136471) =
      [(16900, 2), (16901, 2), (16902, 2)])

/-- Fully split scalar CSR row 136472, above 185987. -/
theorem row_136472 : ordinaryPi (FullData.A.row (136472 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 185987) := ⟨Elkies28.K28R084.datum090.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136472 : Fin 149155) 185987
    Elkies28.K28R084.datum090.translatedRoot Elkies28.K28R084.datum091.translatedRoot Elkies28.K28R084.datum092.translatedRoot
    Elkies28.K28R084.datum090.exponent Elkies28.K28R084.datum091.exponent Elkies28.K28R084.datum092.exponent
    Elkies28.K28R084.datum090.root Elkies28.K28R084.datum091.root Elkies28.K28R084.datum092.root
    16907 16908 16909
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum090 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum090 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum090 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16907, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum091 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum091 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum091 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16908, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum092 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum092 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum092 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16909, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136472) =
      [(16907, 2), (16908, 2), (16909, 2)])

/-- Fully split scalar CSR row 136473, above 186071. -/
theorem row_136473 : ordinaryPi (FullData.A.row (136473 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 186071) := ⟨Elkies28.K28R084.datum099.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136473 : Fin 149155) 186071
    Elkies28.K28R084.datum099.translatedRoot Elkies28.K28R084.datum100.translatedRoot Elkies28.K28R084.datum101.translatedRoot
    Elkies28.K28R084.datum099.exponent Elkies28.K28R084.datum100.exponent Elkies28.K28R084.datum101.exponent
    Elkies28.K28R084.datum099.root Elkies28.K28R084.datum100.root Elkies28.K28R084.datum101.root
    16916 16917 16918
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum099 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum099 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum099 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16916, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum100 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum100 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum100 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16917, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum101 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum101 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum101 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16918, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136473) =
      [(16916, 2), (16917, 2), (16918, 2)])

/-- Fully split scalar CSR row 136474, above 186187. -/
theorem row_136474 : ordinaryPi (FullData.A.row (136474 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 186187) := ⟨Elkies28.K28R084.datum107.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136474 : Fin 149155) 186187
    Elkies28.K28R084.datum107.translatedRoot Elkies28.K28R084.datum108.translatedRoot Elkies28.K28R084.datum109.translatedRoot
    Elkies28.K28R084.datum107.exponent Elkies28.K28R084.datum108.exponent Elkies28.K28R084.datum109.exponent
    Elkies28.K28R084.datum107.root Elkies28.K28R084.datum108.root Elkies28.K28R084.datum109.root
    16924 16925 16926
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum107 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum107 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum107 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16924, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum108 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum108 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum108 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16925, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum109 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum109 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum109 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16926, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136474) =
      [(16924, 2), (16925, 2), (16926, 2)])

/-- Fully split scalar CSR row 136475, above 186191. -/
theorem row_136475 : ordinaryPi (FullData.A.row (136475 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 186191) := ⟨Elkies28.K28R084.datum110.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136475 : Fin 149155) 186191
    Elkies28.K28R084.datum110.translatedRoot Elkies28.K28R084.datum111.translatedRoot Elkies28.K28R084.datum112.translatedRoot
    Elkies28.K28R084.datum110.exponent Elkies28.K28R084.datum111.exponent Elkies28.K28R084.datum112.exponent
    Elkies28.K28R084.datum110.root Elkies28.K28R084.datum111.root Elkies28.K28R084.datum112.root
    16927 16928 16929
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum110 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum110 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum110 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16927, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum111 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum111 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum111 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16928, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum112 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum112 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum112 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16929, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136475) =
      [(16927, 2), (16928, 2), (16929, 2)])

/-- Fully split scalar CSR row 136476, above 186229. -/
theorem row_136476 : ordinaryPi (FullData.A.row (136476 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 186229) := ⟨Elkies28.K28R084.datum113.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136476 : Fin 149155) 186229
    Elkies28.K28R084.datum113.translatedRoot Elkies28.K28R084.datum114.translatedRoot Elkies28.K28R084.datum115.translatedRoot
    Elkies28.K28R084.datum113.exponent Elkies28.K28R084.datum114.exponent Elkies28.K28R084.datum115.exponent
    Elkies28.K28R084.datum113.root Elkies28.K28R084.datum114.root Elkies28.K28R084.datum115.root
    16930 16931 16932
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum113 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum113 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum113 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16930, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum114 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum114 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum114 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16931, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum115 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum115 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum115 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16932, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136476) =
      [(16930, 2), (16931, 2), (16932, 2)])

/-- Fully split scalar CSR row 136477, above 186343. -/
theorem row_136477 : ordinaryPi (FullData.A.row (136477 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 186343) := ⟨Elkies28.K28R084.datum124.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136477 : Fin 149155) 186343
    Elkies28.K28R084.datum124.translatedRoot Elkies28.K28R084.datum125.translatedRoot Elkies28.K28R084.datum126.translatedRoot
    Elkies28.K28R084.datum124.exponent Elkies28.K28R084.datum125.exponent Elkies28.K28R084.datum126.exponent
    Elkies28.K28R084.datum124.root Elkies28.K28R084.datum125.root Elkies28.K28R084.datum126.root
    16941 16942 16943
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum124 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum124 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum124 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16941, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum125 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum125 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum125 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16942, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum126 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum126 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum126 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16943, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136477) =
      [(16941, 2), (16942, 2), (16943, 2)])

/-- Fully split scalar CSR row 136478, above 186551. -/
theorem row_136478 : ordinaryPi (FullData.A.row (136478 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 186551) := ⟨Elkies28.K28R084.datum132.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136478 : Fin 149155) 186551
    Elkies28.K28R084.datum132.translatedRoot Elkies28.K28R084.datum133.translatedRoot Elkies28.K28R084.datum134.translatedRoot
    Elkies28.K28R084.datum132.exponent Elkies28.K28R084.datum133.exponent Elkies28.K28R084.datum134.exponent
    Elkies28.K28R084.datum132.root Elkies28.K28R084.datum133.root Elkies28.K28R084.datum134.root
    16949 16950 16951
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum132 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum132 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum132 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16949, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum133 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum133 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum133 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16950, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum134 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum134 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum134 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16951, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136478) =
      [(16949, 2), (16950, 2), (16951, 2)])

/-- Fully split scalar CSR row 136479, above 186583. -/
theorem row_136479 : ordinaryPi (FullData.A.row (136479 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 186583) := ⟨Elkies28.K28R084.datum137.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136479 : Fin 149155) 186583
    Elkies28.K28R084.datum137.translatedRoot Elkies28.K28R084.datum138.translatedRoot Elkies28.K28R084.datum139.translatedRoot
    Elkies28.K28R084.datum137.exponent Elkies28.K28R084.datum138.exponent Elkies28.K28R084.datum139.exponent
    Elkies28.K28R084.datum137.root Elkies28.K28R084.datum138.root Elkies28.K28R084.datum139.root
    16954 16955 16956
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum137 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum137 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum137 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16954, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum138 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum138 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum138 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16955, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum139 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum139 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum139 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16956, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136479) =
      [(16954, 2), (16955, 2), (16956, 2)])

/-- Fully split scalar CSR row 136480, above 186733. -/
theorem row_136480 : ordinaryPi (FullData.A.row (136480 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 186733) := ⟨Elkies28.K28R084.datum150.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136480 : Fin 149155) 186733
    Elkies28.K28R084.datum150.translatedRoot Elkies28.K28R084.datum151.translatedRoot Elkies28.K28R084.datum152.translatedRoot
    Elkies28.K28R084.datum150.exponent Elkies28.K28R084.datum151.exponent Elkies28.K28R084.datum152.exponent
    Elkies28.K28R084.datum150.root Elkies28.K28R084.datum151.root Elkies28.K28R084.datum152.root
    16967 16968 16969
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum150 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum150 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum150 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16967, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum151 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum151 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum151 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16968, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum152 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum152 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum152 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16969, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136480) =
      [(16967, 2), (16968, 2), (16969, 2)])

/-- Fully split scalar CSR row 136481, above 186763. -/
theorem row_136481 : ordinaryPi (FullData.A.row (136481 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 186763) := ⟨Elkies28.K28R084.datum155.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136481 : Fin 149155) 186763
    Elkies28.K28R084.datum155.translatedRoot Elkies28.K28R084.datum156.translatedRoot Elkies28.K28R084.datum157.translatedRoot
    Elkies28.K28R084.datum155.exponent Elkies28.K28R084.datum156.exponent Elkies28.K28R084.datum157.exponent
    Elkies28.K28R084.datum155.root Elkies28.K28R084.datum156.root Elkies28.K28R084.datum157.root
    16972 16973 16974
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum155 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum155 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum155 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16972, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum156 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum156 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum156 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16973, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum157 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum157 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum157 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16974, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136481) =
      [(16972, 2), (16973, 2), (16974, 2)])

/-- Fully split scalar CSR row 136482, above 186877. -/
theorem row_136482 : ordinaryPi (FullData.A.row (136482 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 186877) := ⟨Elkies28.K28R084.datum162.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136482 : Fin 149155) 186877
    Elkies28.K28R084.datum162.translatedRoot Elkies28.K28R084.datum163.translatedRoot Elkies28.K28R084.datum164.translatedRoot
    Elkies28.K28R084.datum162.exponent Elkies28.K28R084.datum163.exponent Elkies28.K28R084.datum164.exponent
    Elkies28.K28R084.datum162.root Elkies28.K28R084.datum163.root Elkies28.K28R084.datum164.root
    16979 16980 16981
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum162 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum162 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum162 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16979, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum163 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum163 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum163 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16980, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum164 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum164 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum164 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16981, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136482) =
      [(16979, 2), (16980, 2), (16981, 2)])

/-- Fully split scalar CSR row 136483, above 186883. -/
theorem row_136483 : ordinaryPi (FullData.A.row (136483 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 186883) := ⟨Elkies28.K28R084.datum165.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136483 : Fin 149155) 186883
    Elkies28.K28R084.datum165.translatedRoot Elkies28.K28R084.datum166.translatedRoot Elkies28.K28R084.datum167.translatedRoot
    Elkies28.K28R084.datum165.exponent Elkies28.K28R084.datum166.exponent Elkies28.K28R084.datum167.exponent
    Elkies28.K28R084.datum165.root Elkies28.K28R084.datum166.root Elkies28.K28R084.datum167.root
    16982 16983 16984
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum165 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum165 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum165 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16982, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum166 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum166 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum166 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16983, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum167 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum167 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum167 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16984, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136483) =
      [(16982, 2), (16983, 2), (16984, 2)])

/-- Fully split scalar CSR row 136484, above 186959. -/
theorem row_136484 : ordinaryPi (FullData.A.row (136484 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 186959) := ⟨Elkies28.K28R084.datum170.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136484 : Fin 149155) 186959
    Elkies28.K28R084.datum170.translatedRoot Elkies28.K28R084.datum171.translatedRoot Elkies28.K28R084.datum172.translatedRoot
    Elkies28.K28R084.datum170.exponent Elkies28.K28R084.datum171.exponent Elkies28.K28R084.datum172.exponent
    Elkies28.K28R084.datum170.root Elkies28.K28R084.datum171.root Elkies28.K28R084.datum172.root
    16987 16988 16989
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum170 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum170 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum170 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16987, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum171 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum171 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum171 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum172 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum172 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum172 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16989, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136484) =
      [(16987, 2), (16988, 2), (16989, 2)])

/-- Fully split scalar CSR row 136485, above 187111. -/
theorem row_136485 : ordinaryPi (FullData.A.row (136485 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 187111) := ⟨Elkies28.K28R084.datum176.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136485 : Fin 149155) 187111
    Elkies28.K28R084.datum176.translatedRoot Elkies28.K28R084.datum177.translatedRoot Elkies28.K28R084.datum178.translatedRoot
    Elkies28.K28R084.datum176.exponent Elkies28.K28R084.datum177.exponent Elkies28.K28R084.datum178.exponent
    Elkies28.K28R084.datum176.root Elkies28.K28R084.datum177.root Elkies28.K28R084.datum178.root
    16993 16994 16995
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum176 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum176 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum176 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16993, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum177 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum177 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum177 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16994, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum178 ∈ Elkies28.K28C084.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum178 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum178 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16995, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136485) =
      [(16993, 2), (16994, 2), (16995, 2)])

/-- Fully split scalar CSR row 136486, above 187163. -/
theorem row_136486 : ordinaryPi (FullData.A.row (136486 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 187163) := ⟨Elkies28.K28R084.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136486 : Fin 149155) 187163
    Elkies28.K28R084.datum185.translatedRoot Elkies28.K28R084.datum186.translatedRoot Elkies28.K28R084.datum187.translatedRoot
    Elkies28.K28R084.datum185.exponent Elkies28.K28R084.datum186.exponent Elkies28.K28R084.datum187.exponent
    Elkies28.K28R084.datum185.root Elkies28.K28R084.datum186.root Elkies28.K28R084.datum187.root
    17002 17003 17004
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum185 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum185 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum185 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17002, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum186 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum186 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum186 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17003, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum187 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum187 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum187 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17004, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136486) =
      [(17002, 2), (17003, 2), (17004, 2)])

/-- Fully split scalar CSR row 136487, above 187193. -/
theorem row_136487 : ordinaryPi (FullData.A.row (136487 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 187193) := ⟨Elkies28.K28R084.datum190.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136487 : Fin 149155) 187193
    Elkies28.K28R084.datum190.translatedRoot Elkies28.K28R084.datum191.translatedRoot Elkies28.K28R084.datum192.translatedRoot
    Elkies28.K28R084.datum190.exponent Elkies28.K28R084.datum191.exponent Elkies28.K28R084.datum192.exponent
    Elkies28.K28R084.datum190.root Elkies28.K28R084.datum191.root Elkies28.K28R084.datum192.root
    17007 17008 17009
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum190 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum190 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum190 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17007, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum191 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum191 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum191 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17008, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum192 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum192 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum192 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17009, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136487) =
      [(17007, 2), (17008, 2), (17009, 2)])

/-- Fully split scalar CSR row 136488, above 187277. -/
theorem row_136488 : ordinaryPi (FullData.A.row (136488 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 187277) := ⟨Elkies28.K28R084.datum196.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136488 : Fin 149155) 187277
    Elkies28.K28R084.datum196.translatedRoot Elkies28.K28R084.datum197.translatedRoot Elkies28.K28R084.datum198.translatedRoot
    Elkies28.K28R084.datum196.exponent Elkies28.K28R084.datum197.exponent Elkies28.K28R084.datum198.exponent
    Elkies28.K28R084.datum196.root Elkies28.K28R084.datum197.root Elkies28.K28R084.datum198.root
    17013 17014 17015
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum196 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum196 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum196 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17013, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum197 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum197 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum197 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17014, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum198 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum198 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum198 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17015, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136488) =
      [(17013, 2), (17014, 2), (17015, 2)])

/-- Fully split scalar CSR row 136489, above 187393. -/
theorem row_136489 : ordinaryPi (FullData.A.row (136489 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 187393) := ⟨Elkies28.K28R085.datum005.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136489 : Fin 149155) 187393
    Elkies28.K28R085.datum005.translatedRoot Elkies28.K28R085.datum006.translatedRoot Elkies28.K28R085.datum007.translatedRoot
    Elkies28.K28R085.datum005.exponent Elkies28.K28R085.datum006.exponent Elkies28.K28R085.datum007.exponent
    Elkies28.K28R085.datum005.root Elkies28.K28R085.datum006.root Elkies28.K28R085.datum007.root
    17022 17023 17024
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum005 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum005 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum005 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17022, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum006 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum006 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum006 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17023, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum007 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum007 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum007 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17024, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136489) =
      [(17022, 2), (17023, 2), (17024, 2)])

/-- Fully split scalar CSR row 136490, above 187441. -/
theorem row_136490 : ordinaryPi (FullData.A.row (136490 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 187441) := ⟨Elkies28.K28R085.datum010.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136490 : Fin 149155) 187441
    Elkies28.K28R085.datum010.translatedRoot Elkies28.K28R085.datum011.translatedRoot Elkies28.K28R085.datum012.translatedRoot
    Elkies28.K28R085.datum010.exponent Elkies28.K28R085.datum011.exponent Elkies28.K28R085.datum012.exponent
    Elkies28.K28R085.datum010.root Elkies28.K28R085.datum011.root Elkies28.K28R085.datum012.root
    17027 17028 17029
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum010 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum010 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum010 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17027, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum011 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum011 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum011 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17028, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum012 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum012 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum012 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17029, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136490) =
      [(17027, 2), (17028, 2), (17029, 2)])

/-- Fully split scalar CSR row 136491, above 187477. -/
theorem row_136491 : ordinaryPi (FullData.A.row (136491 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 187477) := ⟨Elkies28.K28R085.datum015.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136491 : Fin 149155) 187477
    Elkies28.K28R085.datum015.translatedRoot Elkies28.K28R085.datum016.translatedRoot Elkies28.K28R085.datum017.translatedRoot
    Elkies28.K28R085.datum015.exponent Elkies28.K28R085.datum016.exponent Elkies28.K28R085.datum017.exponent
    Elkies28.K28R085.datum015.root Elkies28.K28R085.datum016.root Elkies28.K28R085.datum017.root
    17032 17033 17034
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum015 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum015 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum015 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17032, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum016 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum016 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum016 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum017 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum017 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum017 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17034, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136491) =
      [(17032, 2), (17033, 2), (17034, 2)])

/-- Fully split scalar CSR row 136492, above 187639. -/
theorem row_136492 : ordinaryPi (FullData.A.row (136492 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 187639) := ⟨Elkies28.K28R085.datum025.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136492 : Fin 149155) 187639
    Elkies28.K28R085.datum025.translatedRoot Elkies28.K28R085.datum026.translatedRoot Elkies28.K28R085.datum027.translatedRoot
    Elkies28.K28R085.datum025.exponent Elkies28.K28R085.datum026.exponent Elkies28.K28R085.datum027.exponent
    Elkies28.K28R085.datum025.root Elkies28.K28R085.datum026.root Elkies28.K28R085.datum027.root
    17042 17043 17044
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum025 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum025 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum025 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17042, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum026 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum026 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum026 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17043, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum027 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum027 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum027 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17044, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136492) =
      [(17042, 2), (17043, 2), (17044, 2)])

/-- Fully split scalar CSR row 136493, above 187699. -/
theorem row_136493 : ordinaryPi (FullData.A.row (136493 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 187699) := ⟨Elkies28.K28R085.datum030.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136493 : Fin 149155) 187699
    Elkies28.K28R085.datum030.translatedRoot Elkies28.K28R085.datum031.translatedRoot Elkies28.K28R085.datum032.translatedRoot
    Elkies28.K28R085.datum030.exponent Elkies28.K28R085.datum031.exponent Elkies28.K28R085.datum032.exponent
    Elkies28.K28R085.datum030.root Elkies28.K28R085.datum031.root Elkies28.K28R085.datum032.root
    17047 17048 17049
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum030 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum030 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum030 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17047, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum031 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum031 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum031 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17048, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum032 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum032 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum032 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17049, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136493) =
      [(17047, 2), (17048, 2), (17049, 2)])

/-- Fully split scalar CSR row 136494, above 187763. -/
theorem row_136494 : ordinaryPi (FullData.A.row (136494 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 187763) := ⟨Elkies28.K28R085.datum035.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136494 : Fin 149155) 187763
    Elkies28.K28R085.datum035.translatedRoot Elkies28.K28R085.datum036.translatedRoot Elkies28.K28R085.datum037.translatedRoot
    Elkies28.K28R085.datum035.exponent Elkies28.K28R085.datum036.exponent Elkies28.K28R085.datum037.exponent
    Elkies28.K28R085.datum035.root Elkies28.K28R085.datum036.root Elkies28.K28R085.datum037.root
    17052 17053 17054
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum035 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum035 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum035 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17052, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum036 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum036 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum036 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17053, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum037 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum037 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum037 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17054, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136494) =
      [(17052, 2), (17053, 2), (17054, 2)])

/-- Fully split scalar CSR row 136495, above 187793. -/
theorem row_136495 : ordinaryPi (FullData.A.row (136495 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 187793) := ⟨Elkies28.K28R085.datum039.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136495 : Fin 149155) 187793
    Elkies28.K28R085.datum039.translatedRoot Elkies28.K28R085.datum040.translatedRoot Elkies28.K28R085.datum041.translatedRoot
    Elkies28.K28R085.datum039.exponent Elkies28.K28R085.datum040.exponent Elkies28.K28R085.datum041.exponent
    Elkies28.K28R085.datum039.root Elkies28.K28R085.datum040.root Elkies28.K28R085.datum041.root
    17056 17057 17058
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum039 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum039 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum039 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17056, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum040 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum040 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum040 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17057, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum041 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum041 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum041 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17058, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136495) =
      [(17056, 2), (17057, 2), (17058, 2)])

/-- Fully split scalar CSR row 136496, above 187951. -/
theorem row_136496 : ordinaryPi (FullData.A.row (136496 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 187951) := ⟨Elkies28.K28R085.datum048.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136496 : Fin 149155) 187951
    Elkies28.K28R085.datum048.translatedRoot Elkies28.K28R085.datum049.translatedRoot Elkies28.K28R085.datum050.translatedRoot
    Elkies28.K28R085.datum048.exponent Elkies28.K28R085.datum049.exponent Elkies28.K28R085.datum050.exponent
    Elkies28.K28R085.datum048.root Elkies28.K28R085.datum049.root Elkies28.K28R085.datum050.root
    17065 17066 17067
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum048 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum048 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum048 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17065, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum049 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum049 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum049 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17066, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum050 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum050 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum050 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17067, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136496) =
      [(17065, 2), (17066, 2), (17067, 2)])

/-- Fully split scalar CSR row 136497, above 188021. -/
theorem row_136497 : ordinaryPi (FullData.A.row (136497 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 188021) := ⟨Elkies28.K28R085.datum055.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136497 : Fin 149155) 188021
    Elkies28.K28R085.datum055.translatedRoot Elkies28.K28R085.datum056.translatedRoot Elkies28.K28R085.datum057.translatedRoot
    Elkies28.K28R085.datum055.exponent Elkies28.K28R085.datum056.exponent Elkies28.K28R085.datum057.exponent
    Elkies28.K28R085.datum055.root Elkies28.K28R085.datum056.root Elkies28.K28R085.datum057.root
    17072 17073 17074
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum055 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum055 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum055 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17072, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum056 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum056 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum056 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17073, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum057 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum057 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum057 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17074, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136497) =
      [(17072, 2), (17073, 2), (17074, 2)])

/-- Fully split scalar CSR row 136498, above 188029. -/
theorem row_136498 : ordinaryPi (FullData.A.row (136498 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 188029) := ⟨Elkies28.K28R085.datum058.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136498 : Fin 149155) 188029
    Elkies28.K28R085.datum058.translatedRoot Elkies28.K28R085.datum059.translatedRoot Elkies28.K28R085.datum060.translatedRoot
    Elkies28.K28R085.datum058.exponent Elkies28.K28R085.datum059.exponent Elkies28.K28R085.datum060.exponent
    Elkies28.K28R085.datum058.root Elkies28.K28R085.datum059.root Elkies28.K28R085.datum060.root
    17075 17076 17077
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum058 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum058 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum058 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17075, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum059 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum059 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum059 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17076, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum060 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum060 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum060 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17077, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136498) =
      [(17075, 2), (17076, 2), (17077, 2)])

/-- Fully split scalar CSR row 136499, above 188143. -/
theorem row_136499 : ordinaryPi (FullData.A.row (136499 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 188143) := ⟨Elkies28.K28R085.datum062.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136499 : Fin 149155) 188143
    Elkies28.K28R085.datum062.translatedRoot Elkies28.K28R085.datum063.translatedRoot Elkies28.K28R085.datum064.translatedRoot
    Elkies28.K28R085.datum062.exponent Elkies28.K28R085.datum063.exponent Elkies28.K28R085.datum064.exponent
    Elkies28.K28R085.datum062.root Elkies28.K28R085.datum063.root Elkies28.K28R085.datum064.root
    17079 17080 17081
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum062 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum062 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum062 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17079, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum063 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum063 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum063 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17080, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum064 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum064 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum064 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17081, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136499) =
      [(17079, 2), (17080, 2), (17081, 2)])

/-- Fully split scalar CSR row 136500, above 188147. -/
theorem row_136500 : ordinaryPi (FullData.A.row (136500 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 188147) := ⟨Elkies28.K28R085.datum065.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136500 : Fin 149155) 188147
    Elkies28.K28R085.datum065.translatedRoot Elkies28.K28R085.datum066.translatedRoot Elkies28.K28R085.datum067.translatedRoot
    Elkies28.K28R085.datum065.exponent Elkies28.K28R085.datum066.exponent Elkies28.K28R085.datum067.exponent
    Elkies28.K28R085.datum065.root Elkies28.K28R085.datum066.root Elkies28.K28R085.datum067.root
    17082 17083 17084
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum065 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum065 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum065 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17082, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum066 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum066 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum066 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17083, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum067 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum067 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum067 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17084, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136500) =
      [(17082, 2), (17083, 2), (17084, 2)])

/-- Fully split scalar CSR row 136501, above 188179. -/
theorem row_136501 : ordinaryPi (FullData.A.row (136501 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 188179) := ⟨Elkies28.K28R085.datum068.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136501 : Fin 149155) 188179
    Elkies28.K28R085.datum068.translatedRoot Elkies28.K28R085.datum069.translatedRoot Elkies28.K28R085.datum070.translatedRoot
    Elkies28.K28R085.datum068.exponent Elkies28.K28R085.datum069.exponent Elkies28.K28R085.datum070.exponent
    Elkies28.K28R085.datum068.root Elkies28.K28R085.datum069.root Elkies28.K28R085.datum070.root
    17085 17086 17087
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum068 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum068 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum068 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17085, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum069 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum069 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum069 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum070 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum070 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum070 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17087, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136501) =
      [(17085, 2), (17086, 2), (17087, 2)])

/-- Fully split scalar CSR row 136502, above 188189. -/
theorem row_136502 : ordinaryPi (FullData.A.row (136502 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 188189) := ⟨Elkies28.K28R085.datum071.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136502 : Fin 149155) 188189
    Elkies28.K28R085.datum071.translatedRoot Elkies28.K28R085.datum072.translatedRoot Elkies28.K28R085.datum073.translatedRoot
    Elkies28.K28R085.datum071.exponent Elkies28.K28R085.datum072.exponent Elkies28.K28R085.datum073.exponent
    Elkies28.K28R085.datum071.root Elkies28.K28R085.datum072.root Elkies28.K28R085.datum073.root
    17088 17089 17090
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum071 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum071 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum071 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17088, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum072 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum072 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum072 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17089, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum073 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum073 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum073 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17090, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136502) =
      [(17088, 2), (17089, 2), (17090, 2)])

/-- Fully split scalar CSR row 136503, above 188197. -/
theorem row_136503 : ordinaryPi (FullData.A.row (136503 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 188197) := ⟨Elkies28.K28R085.datum074.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136503 : Fin 149155) 188197
    Elkies28.K28R085.datum074.translatedRoot Elkies28.K28R085.datum075.translatedRoot Elkies28.K28R085.datum076.translatedRoot
    Elkies28.K28R085.datum074.exponent Elkies28.K28R085.datum075.exponent Elkies28.K28R085.datum076.exponent
    Elkies28.K28R085.datum074.root Elkies28.K28R085.datum075.root Elkies28.K28R085.datum076.root
    17091 17092 17093
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum074 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum074 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum074 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum075 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum075 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum075 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17092, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum076 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum076 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum076 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17093, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136503) =
      [(17091, 2), (17092, 2), (17093, 2)])

/-- Fully split scalar CSR row 136504, above 188323. -/
theorem row_136504 : ordinaryPi (FullData.A.row (136504 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 188323) := ⟨Elkies28.K28R085.datum079.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136504 : Fin 149155) 188323
    Elkies28.K28R085.datum079.translatedRoot Elkies28.K28R085.datum080.translatedRoot Elkies28.K28R085.datum081.translatedRoot
    Elkies28.K28R085.datum079.exponent Elkies28.K28R085.datum080.exponent Elkies28.K28R085.datum081.exponent
    Elkies28.K28R085.datum079.root Elkies28.K28R085.datum080.root Elkies28.K28R085.datum081.root
    17096 17097 17098
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum079 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum079 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum079 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17096, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum080 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum080 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum080 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17097, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum081 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum081 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum081 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17098, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136504) =
      [(17096, 2), (17097, 2), (17098, 2)])

/-- Fully split scalar CSR row 136505, above 188333. -/
theorem row_136505 : ordinaryPi (FullData.A.row (136505 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 188333) := ⟨Elkies28.K28R085.datum082.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136505 : Fin 149155) 188333
    Elkies28.K28R085.datum082.translatedRoot Elkies28.K28R085.datum083.translatedRoot Elkies28.K28R085.datum084.translatedRoot
    Elkies28.K28R085.datum082.exponent Elkies28.K28R085.datum083.exponent Elkies28.K28R085.datum084.exponent
    Elkies28.K28R085.datum082.root Elkies28.K28R085.datum083.root Elkies28.K28R085.datum084.root
    17099 17100 17101
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum082 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum082 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum082 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17099, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum083 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum083 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum083 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17100, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum084 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum084 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum084 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17101, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136505) =
      [(17099, 2), (17100, 2), (17101, 2)])

/-- Fully split scalar CSR row 136506, above 188483. -/
theorem row_136506 : ordinaryPi (FullData.A.row (136506 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 188483) := ⟨Elkies28.K28R085.datum093.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136506 : Fin 149155) 188483
    Elkies28.K28R085.datum093.translatedRoot Elkies28.K28R085.datum094.translatedRoot Elkies28.K28R085.datum095.translatedRoot
    Elkies28.K28R085.datum093.exponent Elkies28.K28R085.datum094.exponent Elkies28.K28R085.datum095.exponent
    Elkies28.K28R085.datum093.root Elkies28.K28R085.datum094.root Elkies28.K28R085.datum095.root
    17110 17111 17112
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum093 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum093 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum093 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum094 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum094 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum094 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17111, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum095 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum095 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum095 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17112, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136506) =
      [(17110, 2), (17111, 2), (17112, 2)])

/-- Fully split scalar CSR row 136507, above 188527. -/
theorem row_136507 : ordinaryPi (FullData.A.row (136507 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 188527) := ⟨Elkies28.K28R085.datum097.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136507 : Fin 149155) 188527
    Elkies28.K28R085.datum097.translatedRoot Elkies28.K28R085.datum098.translatedRoot Elkies28.K28R085.datum099.translatedRoot
    Elkies28.K28R085.datum097.exponent Elkies28.K28R085.datum098.exponent Elkies28.K28R085.datum099.exponent
    Elkies28.K28R085.datum097.root Elkies28.K28R085.datum098.root Elkies28.K28R085.datum099.root
    17114 17115 17116
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum097 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum097 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum097 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17114, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum098 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum098 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum098 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17115, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum099 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum099 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum099 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17116, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136507) =
      [(17114, 2), (17115, 2), (17116, 2)])

/-- Fully split scalar CSR row 136508, above 188563. -/
theorem row_136508 : ordinaryPi (FullData.A.row (136508 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 188563) := ⟨Elkies28.K28R085.datum100.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136508 : Fin 149155) 188563
    Elkies28.K28R085.datum100.translatedRoot Elkies28.K28R085.datum101.translatedRoot Elkies28.K28R085.datum102.translatedRoot
    Elkies28.K28R085.datum100.exponent Elkies28.K28R085.datum101.exponent Elkies28.K28R085.datum102.exponent
    Elkies28.K28R085.datum100.root Elkies28.K28R085.datum101.root Elkies28.K28R085.datum102.root
    17117 17118 17119
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum100 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum100 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum100 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17117, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum101 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum101 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum101 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17118, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum102 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum102 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum102 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17119, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136508) =
      [(17117, 2), (17118, 2), (17119, 2)])

/-- Fully split scalar CSR row 136509, above 188633. -/
theorem row_136509 : ordinaryPi (FullData.A.row (136509 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 188633) := ⟨Elkies28.K28R085.datum104.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136509 : Fin 149155) 188633
    Elkies28.K28R085.datum104.translatedRoot Elkies28.K28R085.datum105.translatedRoot Elkies28.K28R085.datum106.translatedRoot
    Elkies28.K28R085.datum104.exponent Elkies28.K28R085.datum105.exponent Elkies28.K28R085.datum106.exponent
    Elkies28.K28R085.datum104.root Elkies28.K28R085.datum105.root Elkies28.K28R085.datum106.root
    17121 17122 17123
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum104 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum104 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum104 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17121, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum105 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum105 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum105 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17122, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum106 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum106 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum106 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17123, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136509) =
      [(17121, 2), (17122, 2), (17123, 2)])

/-- Fully split scalar CSR row 136510, above 188653. -/
theorem row_136510 : ordinaryPi (FullData.A.row (136510 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 188653) := ⟨Elkies28.K28R085.datum107.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136510 : Fin 149155) 188653
    Elkies28.K28R085.datum107.translatedRoot Elkies28.K28R085.datum108.translatedRoot Elkies28.K28R085.datum109.translatedRoot
    Elkies28.K28R085.datum107.exponent Elkies28.K28R085.datum108.exponent Elkies28.K28R085.datum109.exponent
    Elkies28.K28R085.datum107.root Elkies28.K28R085.datum108.root Elkies28.K28R085.datum109.root
    17124 17125 17126
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum107 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum107 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum107 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17124, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum108 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum108 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum108 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17125, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum109 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum109 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum109 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17126, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136510) =
      [(17124, 2), (17125, 2), (17126, 2)])

/-- Fully split scalar CSR row 136511, above 188693. -/
theorem row_136511 : ordinaryPi (FullData.A.row (136511 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 188693) := ⟨Elkies28.K28R085.datum111.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136511 : Fin 149155) 188693
    Elkies28.K28R085.datum111.translatedRoot Elkies28.K28R085.datum112.translatedRoot Elkies28.K28R085.datum113.translatedRoot
    Elkies28.K28R085.datum111.exponent Elkies28.K28R085.datum112.exponent Elkies28.K28R085.datum113.exponent
    Elkies28.K28R085.datum111.root Elkies28.K28R085.datum112.root Elkies28.K28R085.datum113.root
    17128 17129 17130
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum111 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum111 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum111 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17128, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum112 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum112 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum112 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17129, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum113 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum113 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum113 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17130, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136511) =
      [(17128, 2), (17129, 2), (17130, 2)])

/-- Fully split scalar CSR row 136512, above 188701. -/
theorem row_136512 : ordinaryPi (FullData.A.row (136512 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 188701) := ⟨Elkies28.K28R085.datum114.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136512 : Fin 149155) 188701
    Elkies28.K28R085.datum114.translatedRoot Elkies28.K28R085.datum115.translatedRoot Elkies28.K28R085.datum116.translatedRoot
    Elkies28.K28R085.datum114.exponent Elkies28.K28R085.datum115.exponent Elkies28.K28R085.datum116.exponent
    Elkies28.K28R085.datum114.root Elkies28.K28R085.datum115.root Elkies28.K28R085.datum116.root
    17131 17132 17133
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum114 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum114 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum114 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17131, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum115 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum115 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum115 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17132, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum116 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum116 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum116 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17133, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136512) =
      [(17131, 2), (17132, 2), (17133, 2)])

/-- Fully split scalar CSR row 136513, above 188707. -/
theorem row_136513 : ordinaryPi (FullData.A.row (136513 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 188707) := ⟨Elkies28.K28R085.datum117.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136513 : Fin 149155) 188707
    Elkies28.K28R085.datum117.translatedRoot Elkies28.K28R085.datum118.translatedRoot Elkies28.K28R085.datum119.translatedRoot
    Elkies28.K28R085.datum117.exponent Elkies28.K28R085.datum118.exponent Elkies28.K28R085.datum119.exponent
    Elkies28.K28R085.datum117.root Elkies28.K28R085.datum118.root Elkies28.K28R085.datum119.root
    17134 17135 17136
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum117 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum117 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum117 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17134, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum118 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum118 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum118 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17135, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum119 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum119 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum119 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17136, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136513) =
      [(17134, 2), (17135, 2), (17136, 2)])

/-- Fully split scalar CSR row 136514, above 188801. -/
theorem row_136514 : ordinaryPi (FullData.A.row (136514 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 188801) := ⟨Elkies28.K28R085.datum126.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136514 : Fin 149155) 188801
    Elkies28.K28R085.datum126.translatedRoot Elkies28.K28R085.datum127.translatedRoot Elkies28.K28R085.datum128.translatedRoot
    Elkies28.K28R085.datum126.exponent Elkies28.K28R085.datum127.exponent Elkies28.K28R085.datum128.exponent
    Elkies28.K28R085.datum126.root Elkies28.K28R085.datum127.root Elkies28.K28R085.datum128.root
    17143 17144 17145
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum126 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum126 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum126 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17143, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum127 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum127 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum127 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17144, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum128 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum128 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum128 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17145, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136514) =
      [(17143, 2), (17144, 2), (17145, 2)])

/-- Fully split scalar CSR row 136515, above 188827. -/
theorem row_136515 : ordinaryPi (FullData.A.row (136515 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 188827) := ⟨Elkies28.K28R085.datum129.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136515 : Fin 149155) 188827
    Elkies28.K28R085.datum129.translatedRoot Elkies28.K28R085.datum130.translatedRoot Elkies28.K28R085.datum131.translatedRoot
    Elkies28.K28R085.datum129.exponent Elkies28.K28R085.datum130.exponent Elkies28.K28R085.datum131.exponent
    Elkies28.K28R085.datum129.root Elkies28.K28R085.datum130.root Elkies28.K28R085.datum131.root
    17146 17147 17148
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum129 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum129 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum129 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17146, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum130 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum130 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum130 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17147, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum131 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum131 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum131 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17148, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136515) =
      [(17146, 2), (17147, 2), (17148, 2)])

/-- Fully split scalar CSR row 136516, above 188869. -/
theorem row_136516 : ordinaryPi (FullData.A.row (136516 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 188869) := ⟨Elkies28.K28R085.datum135.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136516 : Fin 149155) 188869
    Elkies28.K28R085.datum135.translatedRoot Elkies28.K28R085.datum136.translatedRoot Elkies28.K28R085.datum137.translatedRoot
    Elkies28.K28R085.datum135.exponent Elkies28.K28R085.datum136.exponent Elkies28.K28R085.datum137.exponent
    Elkies28.K28R085.datum135.root Elkies28.K28R085.datum136.root Elkies28.K28R085.datum137.root
    17152 17153 17154
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum135 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum135 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum135 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17152, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum136 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum136 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum136 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17153, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum137 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum137 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum137 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17154, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136516) =
      [(17152, 2), (17153, 2), (17154, 2)])

/-- Fully split scalar CSR row 136517, above 188953. -/
theorem row_136517 : ordinaryPi (FullData.A.row (136517 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 188953) := ⟨Elkies28.K28R085.datum143.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136517 : Fin 149155) 188953
    Elkies28.K28R085.datum143.translatedRoot Elkies28.K28R085.datum144.translatedRoot Elkies28.K28R085.datum145.translatedRoot
    Elkies28.K28R085.datum143.exponent Elkies28.K28R085.datum144.exponent Elkies28.K28R085.datum145.exponent
    Elkies28.K28R085.datum143.root Elkies28.K28R085.datum144.root Elkies28.K28R085.datum145.root
    17160 17161 17162
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum143 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum143 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum143 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17160, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum144 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum144 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum144 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum145 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum145 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum145 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17162, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136517) =
      [(17160, 2), (17161, 2), (17162, 2)])

/-- Fully split scalar CSR row 136518, above 189019. -/
theorem row_136518 : ordinaryPi (FullData.A.row (136518 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 189019) := ⟨Elkies28.K28R085.datum150.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136518 : Fin 149155) 189019
    Elkies28.K28R085.datum150.translatedRoot Elkies28.K28R085.datum151.translatedRoot Elkies28.K28R085.datum152.translatedRoot
    Elkies28.K28R085.datum150.exponent Elkies28.K28R085.datum151.exponent Elkies28.K28R085.datum152.exponent
    Elkies28.K28R085.datum150.root Elkies28.K28R085.datum151.root Elkies28.K28R085.datum152.root
    17167 17168 17169
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum150 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum150 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum150 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17167, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum151 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum151 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum151 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17168, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum152 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum152 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum152 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17169, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136518) =
      [(17167, 2), (17168, 2), (17169, 2)])

/-- Fully split scalar CSR row 136519, above 189067. -/
theorem row_136519 : ordinaryPi (FullData.A.row (136519 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 189067) := ⟨Elkies28.K28R085.datum155.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136519 : Fin 149155) 189067
    Elkies28.K28R085.datum155.translatedRoot Elkies28.K28R085.datum156.translatedRoot Elkies28.K28R085.datum157.translatedRoot
    Elkies28.K28R085.datum155.exponent Elkies28.K28R085.datum156.exponent Elkies28.K28R085.datum157.exponent
    Elkies28.K28R085.datum155.root Elkies28.K28R085.datum156.root Elkies28.K28R085.datum157.root
    17172 17173 17174
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum155 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum155 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum155 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17172, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum156 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum156 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum156 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17173, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum157 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum157 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum157 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17174, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136519) =
      [(17172, 2), (17173, 2), (17174, 2)])

/-- Fully split scalar CSR row 136520, above 189149. -/
theorem row_136520 : ordinaryPi (FullData.A.row (136520 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 189149) := ⟨Elkies28.K28R085.datum158.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136520 : Fin 149155) 189149
    Elkies28.K28R085.datum158.translatedRoot Elkies28.K28R085.datum159.translatedRoot Elkies28.K28R085.datum160.translatedRoot
    Elkies28.K28R085.datum158.exponent Elkies28.K28R085.datum159.exponent Elkies28.K28R085.datum160.exponent
    Elkies28.K28R085.datum158.root Elkies28.K28R085.datum159.root Elkies28.K28R085.datum160.root
    17175 17176 17177
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum158 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum158 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum158 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17175, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum159 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum159 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum159 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17176, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum160 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum160 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum160 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17177, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136520) =
      [(17175, 2), (17176, 2), (17177, 2)])

/-- Fully split scalar CSR row 136521, above 189271. -/
theorem row_136521 : ordinaryPi (FullData.A.row (136521 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 189271) := ⟨Elkies28.K28R085.datum166.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136521 : Fin 149155) 189271
    Elkies28.K28R085.datum166.translatedRoot Elkies28.K28R085.datum167.translatedRoot Elkies28.K28R085.datum168.translatedRoot
    Elkies28.K28R085.datum166.exponent Elkies28.K28R085.datum167.exponent Elkies28.K28R085.datum168.exponent
    Elkies28.K28R085.datum166.root Elkies28.K28R085.datum167.root Elkies28.K28R085.datum168.root
    17183 17184 17185
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum166 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum166 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum166 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17183, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum167 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum167 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum167 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17184, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum168 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum168 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum168 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17185, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136521) =
      [(17183, 2), (17184, 2), (17185, 2)])

/-- Fully split scalar CSR row 136522, above 189361. -/
theorem row_136522 : ordinaryPi (FullData.A.row (136522 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 189361) := ⟨Elkies28.K28R085.datum172.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136522 : Fin 149155) 189361
    Elkies28.K28R085.datum172.translatedRoot Elkies28.K28R085.datum173.translatedRoot Elkies28.K28R085.datum174.translatedRoot
    Elkies28.K28R085.datum172.exponent Elkies28.K28R085.datum173.exponent Elkies28.K28R085.datum174.exponent
    Elkies28.K28R085.datum172.root Elkies28.K28R085.datum173.root Elkies28.K28R085.datum174.root
    17189 17190 17191
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum172 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum172 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum172 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17189, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum173 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum173 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum173 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17190, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum174 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum174 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum174 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17191, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136522) =
      [(17189, 2), (17190, 2), (17191, 2)])

/-- Fully split scalar CSR row 136523, above 189473. -/
theorem row_136523 : ordinaryPi (FullData.A.row (136523 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 189473) := ⟨Elkies28.K28R085.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136523 : Fin 149155) 189473
    Elkies28.K28R085.datum181.translatedRoot Elkies28.K28R085.datum182.translatedRoot Elkies28.K28R085.datum183.translatedRoot
    Elkies28.K28R085.datum181.exponent Elkies28.K28R085.datum182.exponent Elkies28.K28R085.datum183.exponent
    Elkies28.K28R085.datum181.root Elkies28.K28R085.datum182.root Elkies28.K28R085.datum183.root
    17198 17199 17200
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum181 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum181 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum181 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17198, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum182 ∈ Elkies28.K28C085.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum182 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum182 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17199, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum183 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum183 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum183 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17200, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136523) =
      [(17198, 2), (17199, 2), (17200, 2)])

/-- Fully split scalar CSR row 136524, above 189491. -/
theorem row_136524 : ordinaryPi (FullData.A.row (136524 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 189491) := ⟨Elkies28.K28R085.datum184.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136524 : Fin 149155) 189491
    Elkies28.K28R085.datum184.translatedRoot Elkies28.K28R085.datum185.translatedRoot Elkies28.K28R085.datum186.translatedRoot
    Elkies28.K28R085.datum184.exponent Elkies28.K28R085.datum185.exponent Elkies28.K28R085.datum186.exponent
    Elkies28.K28R085.datum184.root Elkies28.K28R085.datum185.root Elkies28.K28R085.datum186.root
    17201 17202 17203
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum184 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum184 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum184 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17201, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum185 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum185 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum185 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17202, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum186 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum186 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum186 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17203, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136524) =
      [(17201, 2), (17202, 2), (17203, 2)])

/-- Fully split scalar CSR row 136525, above 189547. -/
theorem row_136525 : ordinaryPi (FullData.A.row (136525 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 189547) := ⟨Elkies28.K28R085.datum190.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136525 : Fin 149155) 189547
    Elkies28.K28R085.datum190.translatedRoot Elkies28.K28R085.datum191.translatedRoot Elkies28.K28R085.datum192.translatedRoot
    Elkies28.K28R085.datum190.exponent Elkies28.K28R085.datum191.exponent Elkies28.K28R085.datum192.exponent
    Elkies28.K28R085.datum190.root Elkies28.K28R085.datum191.root Elkies28.K28R085.datum192.root
    17207 17208 17209
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum190 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum190 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum190 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17207, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum191 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum191 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum191 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17208, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum192 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum192 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum192 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17209, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136525) =
      [(17207, 2), (17208, 2), (17209, 2)])

/-- Fully split scalar CSR row 136526, above 189617. -/
theorem row_136526 : ordinaryPi (FullData.A.row (136526 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 189617) := ⟨Elkies28.K28R085.datum197.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136526 : Fin 149155) 189617
    Elkies28.K28R085.datum197.translatedRoot Elkies28.K28R085.datum198.translatedRoot Elkies28.K28R085.datum199.translatedRoot
    Elkies28.K28R085.datum197.exponent Elkies28.K28R085.datum198.exponent Elkies28.K28R085.datum199.exponent
    Elkies28.K28R085.datum197.root Elkies28.K28R085.datum198.root Elkies28.K28R085.datum199.root
    17214 17215 17216
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum197 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum197 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum197 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum198 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum198 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum198 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17215, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum199 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum199 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum199 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R085.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17216, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136526) =
      [(17214, 2), (17215, 2), (17216, 2)])

/-- Fully split scalar CSR row 136527, above 189799. -/
theorem row_136527 : ordinaryPi (FullData.A.row (136527 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 189799) := ⟨Elkies28.K28R086.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136527 : Fin 149155) 189799
    Elkies28.K28R086.datum009.translatedRoot Elkies28.K28R086.datum010.translatedRoot Elkies28.K28R086.datum011.translatedRoot
    Elkies28.K28R086.datum009.exponent Elkies28.K28R086.datum010.exponent Elkies28.K28R086.datum011.exponent
    Elkies28.K28R086.datum009.root Elkies28.K28R086.datum010.root Elkies28.K28R086.datum011.root
    17226 17227 17228
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum009 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum009 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum009 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17226, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum010 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum010 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum010 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17227, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum011 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum011 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum011 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17228, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136527) =
      [(17226, 2), (17227, 2), (17228, 2)])

/-- Fully split scalar CSR row 136528, above 189817. -/
theorem row_136528 : ordinaryPi (FullData.A.row (136528 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 189817) := ⟨Elkies28.K28R086.datum012.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136528 : Fin 149155) 189817
    Elkies28.K28R086.datum012.translatedRoot Elkies28.K28R086.datum013.translatedRoot Elkies28.K28R086.datum014.translatedRoot
    Elkies28.K28R086.datum012.exponent Elkies28.K28R086.datum013.exponent Elkies28.K28R086.datum014.exponent
    Elkies28.K28R086.datum012.root Elkies28.K28R086.datum013.root Elkies28.K28R086.datum014.root
    17229 17230 17231
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum012 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum012 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum012 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17229, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum013 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum013 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum013 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17230, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum014 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum014 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum014 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17231, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136528) =
      [(17229, 2), (17230, 2), (17231, 2)])

/-- Fully split scalar CSR row 136529, above 189887. -/
theorem row_136529 : ordinaryPi (FullData.A.row (136529 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 189887) := ⟨Elkies28.K28R086.datum017.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136529 : Fin 149155) 189887
    Elkies28.K28R086.datum017.translatedRoot Elkies28.K28R086.datum018.translatedRoot Elkies28.K28R086.datum019.translatedRoot
    Elkies28.K28R086.datum017.exponent Elkies28.K28R086.datum018.exponent Elkies28.K28R086.datum019.exponent
    Elkies28.K28R086.datum017.root Elkies28.K28R086.datum018.root Elkies28.K28R086.datum019.root
    17234 17235 17236
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum017 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum017 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum017 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17234, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum018 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum018 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum018 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17235, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum019 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum019 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum019 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17236, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136529) =
      [(17234, 2), (17235, 2), (17236, 2)])

/-- Fully split scalar CSR row 136530, above 189989. -/
theorem row_136530 : ordinaryPi (FullData.A.row (136530 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 189989) := ⟨Elkies28.K28R086.datum024.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136530 : Fin 149155) 189989
    Elkies28.K28R086.datum024.translatedRoot Elkies28.K28R086.datum025.translatedRoot Elkies28.K28R086.datum026.translatedRoot
    Elkies28.K28R086.datum024.exponent Elkies28.K28R086.datum025.exponent Elkies28.K28R086.datum026.exponent
    Elkies28.K28R086.datum024.root Elkies28.K28R086.datum025.root Elkies28.K28R086.datum026.root
    17241 17242 17243
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum024 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum024 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum024 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17241, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum025 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum025 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum025 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17242, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum026 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum026 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum026 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17243, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136530) =
      [(17241, 2), (17242, 2), (17243, 2)])

/-- Fully split scalar CSR row 136531, above 190031. -/
theorem row_136531 : ordinaryPi (FullData.A.row (136531 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 190031) := ⟨Elkies28.K28R086.datum027.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136531 : Fin 149155) 190031
    Elkies28.K28R086.datum027.translatedRoot Elkies28.K28R086.datum028.translatedRoot Elkies28.K28R086.datum029.translatedRoot
    Elkies28.K28R086.datum027.exponent Elkies28.K28R086.datum028.exponent Elkies28.K28R086.datum029.exponent
    Elkies28.K28R086.datum027.root Elkies28.K28R086.datum028.root Elkies28.K28R086.datum029.root
    17244 17245 17246
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum027 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum027 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum027 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum028 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum028 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum028 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17245, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum029 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum029 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum029 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17246, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136531) =
      [(17244, 2), (17245, 2), (17246, 2)])

/-- Fully split scalar CSR row 136532, above 190271. -/
theorem row_136532 : ordinaryPi (FullData.A.row (136532 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 190271) := ⟨Elkies28.K28R086.datum038.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136532 : Fin 149155) 190271
    Elkies28.K28R086.datum038.translatedRoot Elkies28.K28R086.datum039.translatedRoot Elkies28.K28R086.datum040.translatedRoot
    Elkies28.K28R086.datum038.exponent Elkies28.K28R086.datum039.exponent Elkies28.K28R086.datum040.exponent
    Elkies28.K28R086.datum038.root Elkies28.K28R086.datum039.root Elkies28.K28R086.datum040.root
    17255 17256 17257
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum038 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum038 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum038 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17255, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum039 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum039 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum039 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17256, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum040 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum040 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum040 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17257, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136532) =
      [(17255, 2), (17256, 2), (17257, 2)])

/-- Fully split scalar CSR row 136533, above 190321. -/
theorem row_136533 : ordinaryPi (FullData.A.row (136533 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 190321) := ⟨Elkies28.K28R086.datum043.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136533 : Fin 149155) 190321
    Elkies28.K28R086.datum043.translatedRoot Elkies28.K28R086.datum044.translatedRoot Elkies28.K28R086.datum045.translatedRoot
    Elkies28.K28R086.datum043.exponent Elkies28.K28R086.datum044.exponent Elkies28.K28R086.datum045.exponent
    Elkies28.K28R086.datum043.root Elkies28.K28R086.datum044.root Elkies28.K28R086.datum045.root
    17260 17261 17262
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum043 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum043 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum043 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17260, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum044 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum044 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum044 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17261, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum045 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum045 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum045 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17262, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136533) =
      [(17260, 2), (17261, 2), (17262, 2)])

/-- Fully split scalar CSR row 136534, above 190357. -/
theorem row_136534 : ordinaryPi (FullData.A.row (136534 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 190357) := ⟨Elkies28.K28R086.datum048.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136534 : Fin 149155) 190357
    Elkies28.K28R086.datum048.translatedRoot Elkies28.K28R086.datum049.translatedRoot Elkies28.K28R086.datum050.translatedRoot
    Elkies28.K28R086.datum048.exponent Elkies28.K28R086.datum049.exponent Elkies28.K28R086.datum050.exponent
    Elkies28.K28R086.datum048.root Elkies28.K28R086.datum049.root Elkies28.K28R086.datum050.root
    17265 17266 17267
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum048 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum048 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum048 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17265, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum049 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum049 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum049 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17266, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum050 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum050 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum050 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17267, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136534) =
      [(17265, 2), (17266, 2), (17267, 2)])

/-- Fully split scalar CSR row 136535, above 190369. -/
theorem row_136535 : ordinaryPi (FullData.A.row (136535 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 190369) := ⟨Elkies28.K28R086.datum051.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136535 : Fin 149155) 190369
    Elkies28.K28R086.datum051.translatedRoot Elkies28.K28R086.datum052.translatedRoot Elkies28.K28R086.datum053.translatedRoot
    Elkies28.K28R086.datum051.exponent Elkies28.K28R086.datum052.exponent Elkies28.K28R086.datum053.exponent
    Elkies28.K28R086.datum051.root Elkies28.K28R086.datum052.root Elkies28.K28R086.datum053.root
    17268 17269 17270
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum051 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum051 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum051 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17268, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum052 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum052 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum052 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17269, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum053 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum053 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum053 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17270, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136535) =
      [(17268, 2), (17269, 2), (17270, 2)])

/-- Fully split scalar CSR row 136536, above 190633. -/
theorem row_136536 : ordinaryPi (FullData.A.row (136536 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 190633) := ⟨Elkies28.K28R086.datum063.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136536 : Fin 149155) 190633
    Elkies28.K28R086.datum063.translatedRoot Elkies28.K28R086.datum064.translatedRoot Elkies28.K28R086.datum065.translatedRoot
    Elkies28.K28R086.datum063.exponent Elkies28.K28R086.datum064.exponent Elkies28.K28R086.datum065.exponent
    Elkies28.K28R086.datum063.root Elkies28.K28R086.datum064.root Elkies28.K28R086.datum065.root
    17280 17281 17282
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum063 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum063 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum063 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17280, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum064 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum064 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum064 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17281, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum065 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum065 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum065 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17282, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136536) =
      [(17280, 2), (17281, 2), (17282, 2)])

/-- Fully split scalar CSR row 136537, above 190699. -/
theorem row_136537 : ordinaryPi (FullData.A.row (136537 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 190699) := ⟨Elkies28.K28R086.datum066.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136537 : Fin 149155) 190699
    Elkies28.K28R086.datum066.translatedRoot Elkies28.K28R086.datum067.translatedRoot Elkies28.K28R086.datum068.translatedRoot
    Elkies28.K28R086.datum066.exponent Elkies28.K28R086.datum067.exponent Elkies28.K28R086.datum068.exponent
    Elkies28.K28R086.datum066.root Elkies28.K28R086.datum067.root Elkies28.K28R086.datum068.root
    17283 17284 17285
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum066 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum066 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum066 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17283, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum067 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum067 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum067 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17284, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum068 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum068 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum068 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17285, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136537) =
      [(17283, 2), (17284, 2), (17285, 2)])

/-- Fully split scalar CSR row 136538, above 190769. -/
theorem row_136538 : ordinaryPi (FullData.A.row (136538 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 190769) := ⟨Elkies28.K28R086.datum070.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136538 : Fin 149155) 190769
    Elkies28.K28R086.datum070.translatedRoot Elkies28.K28R086.datum071.translatedRoot Elkies28.K28R086.datum072.translatedRoot
    Elkies28.K28R086.datum070.exponent Elkies28.K28R086.datum071.exponent Elkies28.K28R086.datum072.exponent
    Elkies28.K28R086.datum070.root Elkies28.K28R086.datum071.root Elkies28.K28R086.datum072.root
    17287 17288 17289
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum070 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum070 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum070 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17287, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum071 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum071 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum071 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17288, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum072 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum072 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum072 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17289, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136538) =
      [(17287, 2), (17288, 2), (17289, 2)])

/-- Fully split scalar CSR row 136539, above 190829. -/
theorem row_136539 : ordinaryPi (FullData.A.row (136539 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 190829) := ⟨Elkies28.K28R086.datum075.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136539 : Fin 149155) 190829
    Elkies28.K28R086.datum075.translatedRoot Elkies28.K28R086.datum076.translatedRoot Elkies28.K28R086.datum077.translatedRoot
    Elkies28.K28R086.datum075.exponent Elkies28.K28R086.datum076.exponent Elkies28.K28R086.datum077.exponent
    Elkies28.K28R086.datum075.root Elkies28.K28R086.datum076.root Elkies28.K28R086.datum077.root
    17292 17293 17294
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum075 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum075 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum075 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17292, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum076 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum076 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum076 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17293, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum077 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum077 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum077 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17294, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136539) =
      [(17292, 2), (17293, 2), (17294, 2)])

/-- Fully split scalar CSR row 136540, above 191071. -/
theorem row_136540 : ordinaryPi (FullData.A.row (136540 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 191071) := ⟨Elkies28.K28R086.datum086.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136540 : Fin 149155) 191071
    Elkies28.K28R086.datum086.translatedRoot Elkies28.K28R086.datum087.translatedRoot Elkies28.K28R086.datum088.translatedRoot
    Elkies28.K28R086.datum086.exponent Elkies28.K28R086.datum087.exponent Elkies28.K28R086.datum088.exponent
    Elkies28.K28R086.datum086.root Elkies28.K28R086.datum087.root Elkies28.K28R086.datum088.root
    17303 17304 17305
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum086 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum086 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum086 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17303, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum087 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum087 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum087 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17304, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum088 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum088 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum088 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17305, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136540) =
      [(17303, 2), (17304, 2), (17305, 2)])

/-- Fully split scalar CSR row 136541, above 191099. -/
theorem row_136541 : ordinaryPi (FullData.A.row (136541 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 191099) := ⟨Elkies28.K28R086.datum090.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136541 : Fin 149155) 191099
    Elkies28.K28R086.datum090.translatedRoot Elkies28.K28R086.datum091.translatedRoot Elkies28.K28R086.datum092.translatedRoot
    Elkies28.K28R086.datum090.exponent Elkies28.K28R086.datum091.exponent Elkies28.K28R086.datum092.exponent
    Elkies28.K28R086.datum090.root Elkies28.K28R086.datum091.root Elkies28.K28R086.datum092.root
    17307 17308 17309
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum090 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum090 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum090 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17307, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum091 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum091 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum091 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17308, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum092 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum092 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum092 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17309, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136541) =
      [(17307, 2), (17308, 2), (17309, 2)])

/-- Fully split scalar CSR row 136542, above 191119. -/
theorem row_136542 : ordinaryPi (FullData.A.row (136542 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 191119) := ⟨Elkies28.K28R086.datum093.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136542 : Fin 149155) 191119
    Elkies28.K28R086.datum093.translatedRoot Elkies28.K28R086.datum094.translatedRoot Elkies28.K28R086.datum095.translatedRoot
    Elkies28.K28R086.datum093.exponent Elkies28.K28R086.datum094.exponent Elkies28.K28R086.datum095.exponent
    Elkies28.K28R086.datum093.root Elkies28.K28R086.datum094.root Elkies28.K28R086.datum095.root
    17310 17311 17312
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum093 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum093 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum093 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17310, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum094 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum094 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum094 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17311, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum095 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum095 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum095 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17312, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136542) =
      [(17310, 2), (17311, 2), (17312, 2)])

/-- Fully split scalar CSR row 136543, above 191123. -/
theorem row_136543 : ordinaryPi (FullData.A.row (136543 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 191123) := ⟨Elkies28.K28R086.datum096.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136543 : Fin 149155) 191123
    Elkies28.K28R086.datum096.translatedRoot Elkies28.K28R086.datum097.translatedRoot Elkies28.K28R086.datum098.translatedRoot
    Elkies28.K28R086.datum096.exponent Elkies28.K28R086.datum097.exponent Elkies28.K28R086.datum098.exponent
    Elkies28.K28R086.datum096.root Elkies28.K28R086.datum097.root Elkies28.K28R086.datum098.root
    17313 17314 17315
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum096 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum096 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum096 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17313, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum097 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum097 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum097 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17314, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum098 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum098 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum098 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17315, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136543) =
      [(17313, 2), (17314, 2), (17315, 2)])

/-- Fully split scalar CSR row 136544, above 191189. -/
theorem row_136544 : ordinaryPi (FullData.A.row (136544 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 191189) := ⟨Elkies28.K28R086.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136544 : Fin 149155) 191189
    Elkies28.K28R086.datum103.translatedRoot Elkies28.K28R086.datum104.translatedRoot Elkies28.K28R086.datum105.translatedRoot
    Elkies28.K28R086.datum103.exponent Elkies28.K28R086.datum104.exponent Elkies28.K28R086.datum105.exponent
    Elkies28.K28R086.datum103.root Elkies28.K28R086.datum104.root Elkies28.K28R086.datum105.root
    17320 17321 17322
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum103 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum103 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum103 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17320, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum104 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum104 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum104 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum105 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum105 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum105 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17322, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136544) =
      [(17320, 2), (17321, 2), (17322, 2)])

/-- Fully split scalar CSR row 136545, above 191251. -/
theorem row_136545 : ordinaryPi (FullData.A.row (136545 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 191251) := ⟨Elkies28.K28R086.datum108.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136545 : Fin 149155) 191251
    Elkies28.K28R086.datum108.translatedRoot Elkies28.K28R086.datum109.translatedRoot Elkies28.K28R086.datum110.translatedRoot
    Elkies28.K28R086.datum108.exponent Elkies28.K28R086.datum109.exponent Elkies28.K28R086.datum110.exponent
    Elkies28.K28R086.datum108.root Elkies28.K28R086.datum109.root Elkies28.K28R086.datum110.root
    17325 17326 17327
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum108 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum108 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum108 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17325, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum109 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum109 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum109 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17326, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum110 ∈ Elkies28.K28C086.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum110 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum110 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R086.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17327, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136545) =
      [(17325, 2), (17326, 2), (17327, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
