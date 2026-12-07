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
/-- Fully split scalar CSR row 148146, above 1114943. -/
theorem row_148146 : ordinaryPi (FullData.A.row (148146 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1114943) := ⟨Elkies28.K28Z039.datum356.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148146 : Fin 149155) 1114943
    Elkies28.K28Z039.datum356.translatedRoot Elkies28.K28Z039.datum357.translatedRoot Elkies28.K28Z039.datum358.translatedRoot
    Elkies28.K28Z039.datum356.exponent Elkies28.K28Z039.datum357.exponent Elkies28.K28Z039.datum358.exponent
    Elkies28.K28Z039.datum356.root Elkies28.K28Z039.datum357.root Elkies28.K28Z039.datum358.root
    86773 86774 86775
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum356 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum356 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum356 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86773, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum357 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum357 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum357 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86774, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum358 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum358 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum358 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86775, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148146) =
      [(86773, 2), (86774, 2), (86775, 2)])

/-- Fully split scalar CSR row 148147, above 1114987. -/
theorem row_148147 : ordinaryPi (FullData.A.row (148147 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1114987) := ⟨Elkies28.K28Z039.datum360.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148147 : Fin 149155) 1114987
    Elkies28.K28Z039.datum360.translatedRoot Elkies28.K28Z039.datum361.translatedRoot Elkies28.K28Z039.datum362.translatedRoot
    Elkies28.K28Z039.datum360.exponent Elkies28.K28Z039.datum361.exponent Elkies28.K28Z039.datum362.exponent
    Elkies28.K28Z039.datum360.root Elkies28.K28Z039.datum361.root Elkies28.K28Z039.datum362.root
    86777 86778 86779
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum360 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum360 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum360 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86777, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum361 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum361 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum361 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86778, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum362 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum362 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum362 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86779, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148147) =
      [(86777, 2), (86778, 2), (86779, 2)])

/-- Fully split scalar CSR row 148148, above 1115011. -/
theorem row_148148 : ordinaryPi (FullData.A.row (148148 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1115011) := ⟨Elkies28.K28Z039.datum364.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148148 : Fin 149155) 1115011
    Elkies28.K28Z039.datum364.translatedRoot Elkies28.K28Z039.datum365.translatedRoot Elkies28.K28Z039.datum366.translatedRoot
    Elkies28.K28Z039.datum364.exponent Elkies28.K28Z039.datum365.exponent Elkies28.K28Z039.datum366.exponent
    Elkies28.K28Z039.datum364.root Elkies28.K28Z039.datum365.root Elkies28.K28Z039.datum366.root
    86781 86782 86783
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum364 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum364 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum364 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86781, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum365 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum365 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum365 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86782, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum366 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum366 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum366 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86783, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148148) =
      [(86781, 2), (86782, 2), (86783, 2)])

/-- Fully split scalar CSR row 148149, above 1115027. -/
theorem row_148149 : ordinaryPi (FullData.A.row (148149 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1115027) := ⟨Elkies28.K28Z039.datum367.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148149 : Fin 149155) 1115027
    Elkies28.K28Z039.datum367.translatedRoot Elkies28.K28Z039.datum368.translatedRoot Elkies28.K28Z039.datum369.translatedRoot
    Elkies28.K28Z039.datum367.exponent Elkies28.K28Z039.datum368.exponent Elkies28.K28Z039.datum369.exponent
    Elkies28.K28Z039.datum367.root Elkies28.K28Z039.datum368.root Elkies28.K28Z039.datum369.root
    86784 86785 86786
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum367 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum367 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum367 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86784, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum368 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum368 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum368 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86785, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum369 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum369 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum369 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86786, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148149) =
      [(86784, 2), (86785, 2), (86786, 2)])

/-- Fully split scalar CSR row 148150, above 1115237. -/
theorem row_148150 : ordinaryPi (FullData.A.row (148150 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1115237) := ⟨Elkies28.K28Z039.datum376.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148150 : Fin 149155) 1115237
    Elkies28.K28Z039.datum376.translatedRoot Elkies28.K28Z039.datum377.translatedRoot Elkies28.K28Z039.datum378.translatedRoot
    Elkies28.K28Z039.datum376.exponent Elkies28.K28Z039.datum377.exponent Elkies28.K28Z039.datum378.exponent
    Elkies28.K28Z039.datum376.root Elkies28.K28Z039.datum377.root Elkies28.K28Z039.datum378.root
    86793 86794 86795
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum376 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum376 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum376 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86793, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum377 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum377 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum377 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86794, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum378 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum378 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum378 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86795, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148150) =
      [(86793, 2), (86794, 2), (86795, 2)])

/-- Fully split scalar CSR row 148151, above 1115351. -/
theorem row_148151 : ordinaryPi (FullData.A.row (148151 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1115351) := ⟨Elkies28.K28Z039.datum386.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148151 : Fin 149155) 1115351
    Elkies28.K28Z039.datum386.translatedRoot Elkies28.K28Z039.datum387.translatedRoot Elkies28.K28Z039.datum388.translatedRoot
    Elkies28.K28Z039.datum386.exponent Elkies28.K28Z039.datum387.exponent Elkies28.K28Z039.datum388.exponent
    Elkies28.K28Z039.datum386.root Elkies28.K28Z039.datum387.root Elkies28.K28Z039.datum388.root
    86803 86804 86805
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum386 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum386 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum386 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86803, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum387 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum387 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum387 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86804, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum388 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum388 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum388 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86805, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148151) =
      [(86803, 2), (86804, 2), (86805, 2)])

/-- Fully split scalar CSR row 148152, above 1115407. -/
theorem row_148152 : ordinaryPi (FullData.A.row (148152 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1115407) := ⟨Elkies28.K28Z039.datum391.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148152 : Fin 149155) 1115407
    Elkies28.K28Z039.datum391.translatedRoot Elkies28.K28Z039.datum392.translatedRoot Elkies28.K28Z039.datum393.translatedRoot
    Elkies28.K28Z039.datum391.exponent Elkies28.K28Z039.datum392.exponent Elkies28.K28Z039.datum393.exponent
    Elkies28.K28Z039.datum391.root Elkies28.K28Z039.datum392.root Elkies28.K28Z039.datum393.root
    86808 86809 86810
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum391 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum391 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum391 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86808, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum392 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum392 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum392 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86809, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum393 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum393 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum393 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86810, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148152) =
      [(86808, 2), (86809, 2), (86810, 2)])

/-- Fully split scalar CSR row 148153, above 1115497. -/
theorem row_148153 : ordinaryPi (FullData.A.row (148153 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1115497) := ⟨Elkies28.K28Z039.datum396.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148153 : Fin 149155) 1115497
    Elkies28.K28Z039.datum396.translatedRoot Elkies28.K28Z039.datum397.translatedRoot Elkies28.K28Z039.datum398.translatedRoot
    Elkies28.K28Z039.datum396.exponent Elkies28.K28Z039.datum397.exponent Elkies28.K28Z039.datum398.exponent
    Elkies28.K28Z039.datum396.root Elkies28.K28Z039.datum397.root Elkies28.K28Z039.datum398.root
    86813 86814 86815
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum396 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum396 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum396 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86813, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum397 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum397 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum397 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86814, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum398 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum398 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum398 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86815, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148153) =
      [(86813, 2), (86814, 2), (86815, 2)])

/-- Fully split scalar CSR row 148154, above 1115533. -/
theorem row_148154 : ordinaryPi (FullData.A.row (148154 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1115533) := ⟨Elkies28.K28Z039.datum401.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148154 : Fin 149155) 1115533
    Elkies28.K28Z039.datum401.translatedRoot Elkies28.K28Z039.datum402.translatedRoot Elkies28.K28Z039.datum403.translatedRoot
    Elkies28.K28Z039.datum401.exponent Elkies28.K28Z039.datum402.exponent Elkies28.K28Z039.datum403.exponent
    Elkies28.K28Z039.datum401.root Elkies28.K28Z039.datum402.root Elkies28.K28Z039.datum403.root
    86818 86819 86820
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum401 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum401 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum401 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum401 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum401 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86818, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum402 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum402 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum402 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum402 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum402 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86819, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum403 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum403 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum403 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum403 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum403 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86820, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148154) =
      [(86818, 2), (86819, 2), (86820, 2)])

/-- Fully split scalar CSR row 148155, above 1115633. -/
theorem row_148155 : ordinaryPi (FullData.A.row (148155 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1115633) := ⟨Elkies28.K28Z039.datum409.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148155 : Fin 149155) 1115633
    Elkies28.K28Z039.datum409.translatedRoot Elkies28.K28Z039.datum410.translatedRoot Elkies28.K28Z039.datum411.translatedRoot
    Elkies28.K28Z039.datum409.exponent Elkies28.K28Z039.datum410.exponent Elkies28.K28Z039.datum411.exponent
    Elkies28.K28Z039.datum409.root Elkies28.K28Z039.datum410.root Elkies28.K28Z039.datum411.root
    86826 86827 86828
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum409 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum409 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum409 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum409 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum409 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86826, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum410 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum410 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum410 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum410 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum410 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86827, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum411 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum411 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum411 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum411 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum411 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86828, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148155) =
      [(86826, 2), (86827, 2), (86828, 2)])

/-- Fully split scalar CSR row 148156, above 1115711. -/
theorem row_148156 : ordinaryPi (FullData.A.row (148156 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1115711) := ⟨Elkies28.K28Z039.datum416.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148156 : Fin 149155) 1115711
    Elkies28.K28Z039.datum416.translatedRoot Elkies28.K28Z039.datum417.translatedRoot Elkies28.K28Z039.datum418.translatedRoot
    Elkies28.K28Z039.datum416.exponent Elkies28.K28Z039.datum417.exponent Elkies28.K28Z039.datum418.exponent
    Elkies28.K28Z039.datum416.root Elkies28.K28Z039.datum417.root Elkies28.K28Z039.datum418.root
    86833 86834 86835
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum416 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum416 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum416 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum416 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum416 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum417 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum417 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum417 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum417 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum417 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86834, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum418 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum418 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum418 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum418 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum418 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86835, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148156) =
      [(86833, 2), (86834, 2), (86835, 2)])

/-- Fully split scalar CSR row 148157, above 1115911. -/
theorem row_148157 : ordinaryPi (FullData.A.row (148157 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1115911) := ⟨Elkies28.K28Z039.datum426.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148157 : Fin 149155) 1115911
    Elkies28.K28Z039.datum426.translatedRoot Elkies28.K28Z039.datum427.translatedRoot Elkies28.K28Z039.datum428.translatedRoot
    Elkies28.K28Z039.datum426.exponent Elkies28.K28Z039.datum427.exponent Elkies28.K28Z039.datum428.exponent
    Elkies28.K28Z039.datum426.root Elkies28.K28Z039.datum427.root Elkies28.K28Z039.datum428.root
    86843 86844 86845
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum426 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum426 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum426 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum426 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum426 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86843, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum427 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum427 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum427 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum427 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum427 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86844, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum428 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum428 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum428 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum428 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum428 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86845, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148157) =
      [(86843, 2), (86844, 2), (86845, 2)])

/-- Fully split scalar CSR row 148158, above 1116107. -/
theorem row_148158 : ordinaryPi (FullData.A.row (148158 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1116107) := ⟨Elkies28.K28Z039.datum435.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148158 : Fin 149155) 1116107
    Elkies28.K28Z039.datum435.translatedRoot Elkies28.K28Z039.datum436.translatedRoot Elkies28.K28Z039.datum437.translatedRoot
    Elkies28.K28Z039.datum435.exponent Elkies28.K28Z039.datum436.exponent Elkies28.K28Z039.datum437.exponent
    Elkies28.K28Z039.datum435.root Elkies28.K28Z039.datum436.root Elkies28.K28Z039.datum437.root
    86852 86853 86854
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum435 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum435 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum435 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum435 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum435 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86852, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum436 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum436 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum436 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum436 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum436 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86853, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum437 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum437 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum437 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum437 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum437 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86854, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148158) =
      [(86852, 2), (86853, 2), (86854, 2)])

/-- Fully split scalar CSR row 148159, above 1116229. -/
theorem row_148159 : ordinaryPi (FullData.A.row (148159 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1116229) := ⟨Elkies28.K28Z039.datum441.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148159 : Fin 149155) 1116229
    Elkies28.K28Z039.datum441.translatedRoot Elkies28.K28Z039.datum442.translatedRoot Elkies28.K28Z039.datum443.translatedRoot
    Elkies28.K28Z039.datum441.exponent Elkies28.K28Z039.datum442.exponent Elkies28.K28Z039.datum443.exponent
    Elkies28.K28Z039.datum441.root Elkies28.K28Z039.datum442.root Elkies28.K28Z039.datum443.root
    86858 86859 86860
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum441 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum441 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum441 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum441 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum441 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum442 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum442 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum442 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum442 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum442 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86859, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum443 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum443 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum443 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum443 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum443 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86860, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148159) =
      [(86858, 2), (86859, 2), (86860, 2)])

/-- Fully split scalar CSR row 148160, above 1116439. -/
theorem row_148160 : ordinaryPi (FullData.A.row (148160 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1116439) := ⟨Elkies28.K28Z039.datum455.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148160 : Fin 149155) 1116439
    Elkies28.K28Z039.datum455.translatedRoot Elkies28.K28Z039.datum456.translatedRoot Elkies28.K28Z039.datum457.translatedRoot
    Elkies28.K28Z039.datum455.exponent Elkies28.K28Z039.datum456.exponent Elkies28.K28Z039.datum457.exponent
    Elkies28.K28Z039.datum455.root Elkies28.K28Z039.datum456.root Elkies28.K28Z039.datum457.root
    86872 86873 86874
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum455 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum455 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum455 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum455 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum455 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86872, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum456 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum456 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum456 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum456 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum456 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86873, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum457 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum457 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum457 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum457 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum457 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86874, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148160) =
      [(86872, 2), (86873, 2), (86874, 2)])

/-- Fully split scalar CSR row 148161, above 1116449. -/
theorem row_148161 : ordinaryPi (FullData.A.row (148161 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1116449) := ⟨Elkies28.K28Z039.datum458.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148161 : Fin 149155) 1116449
    Elkies28.K28Z039.datum458.translatedRoot Elkies28.K28Z039.datum459.translatedRoot Elkies28.K28Z039.datum460.translatedRoot
    Elkies28.K28Z039.datum458.exponent Elkies28.K28Z039.datum459.exponent Elkies28.K28Z039.datum460.exponent
    Elkies28.K28Z039.datum458.root Elkies28.K28Z039.datum459.root Elkies28.K28Z039.datum460.root
    86875 86876 86877
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum458 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum458 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum458 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum458 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum458 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86875, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum459 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum459 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum459 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum459 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum459 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86876, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum460 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum460 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum460 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum460 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum460 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86877, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148161) =
      [(86875, 2), (86876, 2), (86877, 2)])

/-- Fully split scalar CSR row 148162, above 1116523. -/
theorem row_148162 : ordinaryPi (FullData.A.row (148162 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1116523) := ⟨Elkies28.K28Z039.datum463.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148162 : Fin 149155) 1116523
    Elkies28.K28Z039.datum463.translatedRoot Elkies28.K28Z039.datum464.translatedRoot Elkies28.K28Z039.datum465.translatedRoot
    Elkies28.K28Z039.datum463.exponent Elkies28.K28Z039.datum464.exponent Elkies28.K28Z039.datum465.exponent
    Elkies28.K28Z039.datum463.root Elkies28.K28Z039.datum464.root Elkies28.K28Z039.datum465.root
    86880 86881 86882
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum463 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum463 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum463 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum463 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum463 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86880, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum464 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum464 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum464 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum464 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum464 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86881, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum465 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum465 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum465 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum465 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum465 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86882, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148162) =
      [(86880, 2), (86881, 2), (86882, 2)])

/-- Fully split scalar CSR row 148163, above 1116569. -/
theorem row_148163 : ordinaryPi (FullData.A.row (148163 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1116569) := ⟨Elkies28.K28Z039.datum467.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148163 : Fin 149155) 1116569
    Elkies28.K28Z039.datum467.translatedRoot Elkies28.K28Z039.datum468.translatedRoot Elkies28.K28Z039.datum469.translatedRoot
    Elkies28.K28Z039.datum467.exponent Elkies28.K28Z039.datum468.exponent Elkies28.K28Z039.datum469.exponent
    Elkies28.K28Z039.datum467.root Elkies28.K28Z039.datum468.root Elkies28.K28Z039.datum469.root
    86884 86885 86886
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum467 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum467 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum467 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum467 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum467 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86884, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum468 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum468 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum468 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum468 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum468 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86885, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum469 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum469 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum469 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum469 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum469 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86886, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148163) =
      [(86884, 2), (86885, 2), (86886, 2)])

/-- Fully split scalar CSR row 148164, above 1116677. -/
theorem row_148164 : ordinaryPi (FullData.A.row (148164 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1116677) := ⟨Elkies28.K28Z039.datum475.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148164 : Fin 149155) 1116677
    Elkies28.K28Z039.datum475.translatedRoot Elkies28.K28Z039.datum476.translatedRoot Elkies28.K28Z039.datum477.translatedRoot
    Elkies28.K28Z039.datum475.exponent Elkies28.K28Z039.datum476.exponent Elkies28.K28Z039.datum477.exponent
    Elkies28.K28Z039.datum475.root Elkies28.K28Z039.datum476.root Elkies28.K28Z039.datum477.root
    86892 86893 86894
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum475 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum475 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum475 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum475 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum475 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86892, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum476 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum476 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum476 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum476 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum476 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86893, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum477 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum477 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum477 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum477 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum477 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86894, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148164) =
      [(86892, 2), (86893, 2), (86894, 2)])

/-- Fully split scalar CSR row 148165, above 1116859. -/
theorem row_148165 : ordinaryPi (FullData.A.row (148165 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1116859) := ⟨Elkies28.K28Z039.datum484.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148165 : Fin 149155) 1116859
    Elkies28.K28Z039.datum484.translatedRoot Elkies28.K28Z039.datum485.translatedRoot Elkies28.K28Z039.datum486.translatedRoot
    Elkies28.K28Z039.datum484.exponent Elkies28.K28Z039.datum485.exponent Elkies28.K28Z039.datum486.exponent
    Elkies28.K28Z039.datum484.root Elkies28.K28Z039.datum485.root Elkies28.K28Z039.datum486.root
    86901 86902 86903
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum484 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum484 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum484 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum484 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum484 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86901, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum485 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum485 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum485 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum485 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum485 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86902, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum486 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum486 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum486 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum486 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum486 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86903, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148165) =
      [(86901, 2), (86902, 2), (86903, 2)])

/-- Fully split scalar CSR row 148166, above 1116911. -/
theorem row_148166 : ordinaryPi (FullData.A.row (148166 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1116911) := ⟨Elkies28.K28Z039.datum488.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148166 : Fin 149155) 1116911
    Elkies28.K28Z039.datum488.translatedRoot Elkies28.K28Z039.datum489.translatedRoot Elkies28.K28Z039.datum490.translatedRoot
    Elkies28.K28Z039.datum488.exponent Elkies28.K28Z039.datum489.exponent Elkies28.K28Z039.datum490.exponent
    Elkies28.K28Z039.datum488.root Elkies28.K28Z039.datum489.root Elkies28.K28Z039.datum490.root
    86905 86906 86907
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum488 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum488 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum488 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum488 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum488 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86905, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum489 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum489 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum489 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum489 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum489 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86906, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum490 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum490 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum490 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum490 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum490 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86907, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148166) =
      [(86905, 2), (86906, 2), (86907, 2)])

/-- Fully split scalar CSR row 148167, above 1117013. -/
theorem row_148167 : ordinaryPi (FullData.A.row (148167 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1117013) := ⟨Elkies28.K28Z039.datum496.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148167 : Fin 149155) 1117013
    Elkies28.K28Z039.datum496.translatedRoot Elkies28.K28Z039.datum497.translatedRoot Elkies28.K28Z039.datum498.translatedRoot
    Elkies28.K28Z039.datum496.exponent Elkies28.K28Z039.datum497.exponent Elkies28.K28Z039.datum498.exponent
    Elkies28.K28Z039.datum496.root Elkies28.K28Z039.datum497.root Elkies28.K28Z039.datum498.root
    86913 86914 86915
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum496 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum496 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum496 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum496 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum496 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86913, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum497 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum497 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum497 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum497 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum497 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86914, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum498 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum498 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum498 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum498 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum498 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86915, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148167) =
      [(86913, 2), (86914, 2), (86915, 2)])

/-- Fully split scalar CSR row 148168, above 1117027. -/
theorem row_148168 : ordinaryPi (FullData.A.row (148168 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1117027) := ⟨Elkies28.K28Z039.datum499.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148168 : Fin 149155) 1117027
    Elkies28.K28Z039.datum499.translatedRoot Elkies28.K28Z039.datum500.translatedRoot Elkies28.K28Z039.datum501.translatedRoot
    Elkies28.K28Z039.datum499.exponent Elkies28.K28Z039.datum500.exponent Elkies28.K28Z039.datum501.exponent
    Elkies28.K28Z039.datum499.root Elkies28.K28Z039.datum500.root Elkies28.K28Z039.datum501.root
    86916 86917 86918
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum499 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum499 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum499 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum499 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum499 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86916, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum500 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum500 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum500 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum500 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum500 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86917, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum501 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum501 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum501 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum501 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum501 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86918, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148168) =
      [(86916, 2), (86917, 2), (86918, 2)])

/-- Fully split scalar CSR row 148169, above 1117247. -/
theorem row_148169 : ordinaryPi (FullData.A.row (148169 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1117247) := ⟨Elkies28.K28Z039.datum508.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148169 : Fin 149155) 1117247
    Elkies28.K28Z039.datum508.translatedRoot Elkies28.K28Z039.datum509.translatedRoot Elkies28.K28Z039.datum510.translatedRoot
    Elkies28.K28Z039.datum508.exponent Elkies28.K28Z039.datum509.exponent Elkies28.K28Z039.datum510.exponent
    Elkies28.K28Z039.datum508.root Elkies28.K28Z039.datum509.root Elkies28.K28Z039.datum510.root
    86925 86926 86927
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum508 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum508 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum508 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum508 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum508 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86925, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum509 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum509 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum509 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum509 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum509 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86926, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum510 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum510 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum510 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum510 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum510 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86927, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148169) =
      [(86925, 2), (86926, 2), (86927, 2)])

/-- Fully split scalar CSR row 148170, above 1117253. -/
theorem row_148170 : ordinaryPi (FullData.A.row (148170 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1117253) := ⟨Elkies28.K28Z039.datum511.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148170 : Fin 149155) 1117253
    Elkies28.K28Z039.datum511.translatedRoot Elkies28.K28Z039.datum512.translatedRoot Elkies28.K28Z039.datum513.translatedRoot
    Elkies28.K28Z039.datum511.exponent Elkies28.K28Z039.datum512.exponent Elkies28.K28Z039.datum513.exponent
    Elkies28.K28Z039.datum511.root Elkies28.K28Z039.datum512.root Elkies28.K28Z039.datum513.root
    86928 86929 86930
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum511 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum511 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum511 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum511 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum511 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86928, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum512 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum512 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum512 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum512 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum512 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86929, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum513 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum513 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum513 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum513 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum513 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86930, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148170) =
      [(86928, 2), (86929, 2), (86930, 2)])

/-- Fully split scalar CSR row 148171, above 1117321. -/
theorem row_148171 : ordinaryPi (FullData.A.row (148171 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1117321) := ⟨Elkies28.K28Z039.datum517.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148171 : Fin 149155) 1117321
    Elkies28.K28Z039.datum517.translatedRoot Elkies28.K28Z039.datum518.translatedRoot Elkies28.K28Z039.datum519.translatedRoot
    Elkies28.K28Z039.datum517.exponent Elkies28.K28Z039.datum518.exponent Elkies28.K28Z039.datum519.exponent
    Elkies28.K28Z039.datum517.root Elkies28.K28Z039.datum518.root Elkies28.K28Z039.datum519.root
    86934 86935 86936
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum517 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum517 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum517 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum517 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum517 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum518 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum518 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum518 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum518 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum518 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86935, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum519 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum519 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum519 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum519 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum519 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86936, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148171) =
      [(86934, 2), (86935, 2), (86936, 2)])

/-- Fully split scalar CSR row 148172, above 1117483. -/
theorem row_148172 : ordinaryPi (FullData.A.row (148172 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1117483) := ⟨Elkies28.K28Z039.datum528.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148172 : Fin 149155) 1117483
    Elkies28.K28Z039.datum528.translatedRoot Elkies28.K28Z039.datum529.translatedRoot Elkies28.K28Z039.datum530.translatedRoot
    Elkies28.K28Z039.datum528.exponent Elkies28.K28Z039.datum529.exponent Elkies28.K28Z039.datum530.exponent
    Elkies28.K28Z039.datum528.root Elkies28.K28Z039.datum529.root Elkies28.K28Z039.datum530.root
    86945 86946 86947
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum528 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum528 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum528 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum528 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum528 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86945, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum529 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum529 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum529 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum529 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum529 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86946, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum530 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum530 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum530 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum530 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum530 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86947, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148172) =
      [(86945, 2), (86946, 2), (86947, 2)])

/-- Fully split scalar CSR row 148173, above 1117553. -/
theorem row_148173 : ordinaryPi (FullData.A.row (148173 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1117553) := ⟨Elkies28.K28Z039.datum533.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148173 : Fin 149155) 1117553
    Elkies28.K28Z039.datum533.translatedRoot Elkies28.K28Z039.datum534.translatedRoot Elkies28.K28Z039.datum535.translatedRoot
    Elkies28.K28Z039.datum533.exponent Elkies28.K28Z039.datum534.exponent Elkies28.K28Z039.datum535.exponent
    Elkies28.K28Z039.datum533.root Elkies28.K28Z039.datum534.root Elkies28.K28Z039.datum535.root
    86950 86951 86952
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum533 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum533 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum533 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum533 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum533 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86950, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum534 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum534 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum534 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum534 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum534 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86951, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum535 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum535 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum535 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum535 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum535 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86952, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148173) =
      [(86950, 2), (86951, 2), (86952, 2)])

/-- Fully split scalar CSR row 148174, above 1117609. -/
theorem row_148174 : ordinaryPi (FullData.A.row (148174 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1117609) := ⟨Elkies28.K28Z039.datum539.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148174 : Fin 149155) 1117609
    Elkies28.K28Z039.datum539.translatedRoot Elkies28.K28Z039.datum540.translatedRoot Elkies28.K28Z039.datum541.translatedRoot
    Elkies28.K28Z039.datum539.exponent Elkies28.K28Z039.datum540.exponent Elkies28.K28Z039.datum541.exponent
    Elkies28.K28Z039.datum539.root Elkies28.K28Z039.datum540.root Elkies28.K28Z039.datum541.root
    86956 86957 86958
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum539 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum539 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum539 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum539 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum539 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86956, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum540 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum540 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum540 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum540 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum540 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86957, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum541 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum541 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum541 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum541 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum541 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86958, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148174) =
      [(86956, 2), (86957, 2), (86958, 2)])

/-- Fully split scalar CSR row 148175, above 1117741. -/
theorem row_148175 : ordinaryPi (FullData.A.row (148175 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1117741) := ⟨Elkies28.K28Z039.datum548.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148175 : Fin 149155) 1117741
    Elkies28.K28Z039.datum548.translatedRoot Elkies28.K28Z039.datum549.translatedRoot Elkies28.K28Z039.datum550.translatedRoot
    Elkies28.K28Z039.datum548.exponent Elkies28.K28Z039.datum549.exponent Elkies28.K28Z039.datum550.exponent
    Elkies28.K28Z039.datum548.root Elkies28.K28Z039.datum549.root Elkies28.K28Z039.datum550.root
    86965 86966 86967
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum548 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum548 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum548 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum548 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum548 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86965, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum549 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum549 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum549 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum549 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum549 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86966, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum550 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum550 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum550 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum550 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum550 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86967, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148175) =
      [(86965, 2), (86966, 2), (86967, 2)])

/-- Fully split scalar CSR row 148176, above 1117769. -/
theorem row_148176 : ordinaryPi (FullData.A.row (148176 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1117769) := ⟨Elkies28.K28Z039.datum552.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148176 : Fin 149155) 1117769
    Elkies28.K28Z039.datum552.translatedRoot Elkies28.K28Z039.datum553.translatedRoot Elkies28.K28Z039.datum554.translatedRoot
    Elkies28.K28Z039.datum552.exponent Elkies28.K28Z039.datum553.exponent Elkies28.K28Z039.datum554.exponent
    Elkies28.K28Z039.datum552.root Elkies28.K28Z039.datum553.root Elkies28.K28Z039.datum554.root
    86969 86970 86971
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum552 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum552 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum552 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum552 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum552 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86969, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum553 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum553 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum553 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum553 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum553 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86970, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum554 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum554 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum554 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum554 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum554 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86971, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148176) =
      [(86969, 2), (86970, 2), (86971, 2)])

/-- Fully split scalar CSR row 148177, above 1117877. -/
theorem row_148177 : ordinaryPi (FullData.A.row (148177 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1117877) := ⟨Elkies28.K28Z039.datum561.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148177 : Fin 149155) 1117877
    Elkies28.K28Z039.datum561.translatedRoot Elkies28.K28Z039.datum562.translatedRoot Elkies28.K28Z039.datum563.translatedRoot
    Elkies28.K28Z039.datum561.exponent Elkies28.K28Z039.datum562.exponent Elkies28.K28Z039.datum563.exponent
    Elkies28.K28Z039.datum561.root Elkies28.K28Z039.datum562.root Elkies28.K28Z039.datum563.root
    86978 86979 86980
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum561 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum561 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum561 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum561 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum561 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86978, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum562 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum562 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum562 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum562 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum562 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86979, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum563 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum563 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum563 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum563 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum563 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86980, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148177) =
      [(86978, 2), (86979, 2), (86980, 2)])

/-- Fully split scalar CSR row 148178, above 1117901. -/
theorem row_148178 : ordinaryPi (FullData.A.row (148178 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1117901) := ⟨Elkies28.K28Z039.datum564.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148178 : Fin 149155) 1117901
    Elkies28.K28Z039.datum564.translatedRoot Elkies28.K28Z039.datum565.translatedRoot Elkies28.K28Z039.datum566.translatedRoot
    Elkies28.K28Z039.datum564.exponent Elkies28.K28Z039.datum565.exponent Elkies28.K28Z039.datum566.exponent
    Elkies28.K28Z039.datum564.root Elkies28.K28Z039.datum565.root Elkies28.K28Z039.datum566.root
    86981 86982 86983
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum564 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum564 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum564 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum564 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum564 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86981, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum565 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum565 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum565 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum565 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum565 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86982, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum566 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum566 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum566 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum566 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum566 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86983, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148178) =
      [(86981, 2), (86982, 2), (86983, 2)])

/-- Fully split scalar CSR row 148179, above 1118003. -/
theorem row_148179 : ordinaryPi (FullData.A.row (148179 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1118003) := ⟨Elkies28.K28Z039.datum571.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148179 : Fin 149155) 1118003
    Elkies28.K28Z039.datum571.translatedRoot Elkies28.K28Z039.datum572.translatedRoot Elkies28.K28Z039.datum573.translatedRoot
    Elkies28.K28Z039.datum571.exponent Elkies28.K28Z039.datum572.exponent Elkies28.K28Z039.datum573.exponent
    Elkies28.K28Z039.datum571.root Elkies28.K28Z039.datum572.root Elkies28.K28Z039.datum573.root
    86988 86989 86990
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum571 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum571 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum571 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum571 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum571 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum572 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum572 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum572 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum572 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum572 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86989, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum573 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum573 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum573 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum573 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum573 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86990, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148179) =
      [(86988, 2), (86989, 2), (86990, 2)])

/-- Fully split scalar CSR row 148180, above 1118063. -/
theorem row_148180 : ordinaryPi (FullData.A.row (148180 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1118063) := ⟨Elkies28.K28Z039.datum576.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148180 : Fin 149155) 1118063
    Elkies28.K28Z039.datum576.translatedRoot Elkies28.K28Z039.datum577.translatedRoot Elkies28.K28Z039.datum578.translatedRoot
    Elkies28.K28Z039.datum576.exponent Elkies28.K28Z039.datum577.exponent Elkies28.K28Z039.datum578.exponent
    Elkies28.K28Z039.datum576.root Elkies28.K28Z039.datum577.root Elkies28.K28Z039.datum578.root
    86993 86994 86995
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum576 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum576 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum576 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum576 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum576 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86993, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum577 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum577 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum577 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum577 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum577 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86994, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum578 ∈ Elkies28.K28C434.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum578 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum578 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum578 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum578 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86995, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148180) =
      [(86993, 2), (86994, 2), (86995, 2)])

/-- Fully split scalar CSR row 148181, above 1118197. -/
theorem row_148181 : ordinaryPi (FullData.A.row (148181 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1118197) := ⟨Elkies28.K28Z039.datum584.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148181 : Fin 149155) 1118197
    Elkies28.K28Z039.datum584.translatedRoot Elkies28.K28Z039.datum585.translatedRoot Elkies28.K28Z039.datum586.translatedRoot
    Elkies28.K28Z039.datum584.exponent Elkies28.K28Z039.datum585.exponent Elkies28.K28Z039.datum586.exponent
    Elkies28.K28Z039.datum584.root Elkies28.K28Z039.datum585.root Elkies28.K28Z039.datum586.root
    87001 87002 87003
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum584 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum584 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum584 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum584 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum584 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87001, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum585 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum585 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum585 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum585 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum585 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87002, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum586 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum586 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum586 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum586 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum586 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87003, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148181) =
      [(87001, 2), (87002, 2), (87003, 2)])

/-- Fully split scalar CSR row 148182, above 1118339. -/
theorem row_148182 : ordinaryPi (FullData.A.row (148182 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1118339) := ⟨Elkies28.K28Z039.datum591.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148182 : Fin 149155) 1118339
    Elkies28.K28Z039.datum591.translatedRoot Elkies28.K28Z039.datum592.translatedRoot Elkies28.K28Z039.datum593.translatedRoot
    Elkies28.K28Z039.datum591.exponent Elkies28.K28Z039.datum592.exponent Elkies28.K28Z039.datum593.exponent
    Elkies28.K28Z039.datum591.root Elkies28.K28Z039.datum592.root Elkies28.K28Z039.datum593.root
    87008 87009 87010
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum591 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum591 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum591 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum591 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum591 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87008, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum592 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum592 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum592 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum592 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum592 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87009, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum593 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum593 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum593 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum593 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum593 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87010, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148182) =
      [(87008, 2), (87009, 2), (87010, 2)])

/-- Fully split scalar CSR row 148183, above 1118837. -/
theorem row_148183 : ordinaryPi (FullData.A.row (148183 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1118837) := ⟨Elkies28.K28Z039.datum614.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148183 : Fin 149155) 1118837
    Elkies28.K28Z039.datum614.translatedRoot Elkies28.K28Z039.datum615.translatedRoot Elkies28.K28Z039.datum616.translatedRoot
    Elkies28.K28Z039.datum614.exponent Elkies28.K28Z039.datum615.exponent Elkies28.K28Z039.datum616.exponent
    Elkies28.K28Z039.datum614.root Elkies28.K28Z039.datum615.root Elkies28.K28Z039.datum616.root
    87031 87032 87033
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum614 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum614 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum614 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum614 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum614 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87031, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum615 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum615 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum615 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum615 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum615 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87032, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum616 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum616 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum616 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum616 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum616 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87033, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148183) =
      [(87031, 2), (87032, 2), (87033, 2)])

/-- Fully split scalar CSR row 148184, above 1118921. -/
theorem row_148184 : ordinaryPi (FullData.A.row (148184 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1118921) := ⟨Elkies28.K28Z039.datum621.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148184 : Fin 149155) 1118921
    Elkies28.K28Z039.datum621.translatedRoot Elkies28.K28Z039.datum622.translatedRoot Elkies28.K28Z039.datum623.translatedRoot
    Elkies28.K28Z039.datum621.exponent Elkies28.K28Z039.datum622.exponent Elkies28.K28Z039.datum623.exponent
    Elkies28.K28Z039.datum621.root Elkies28.K28Z039.datum622.root Elkies28.K28Z039.datum623.root
    87038 87039 87040
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum621 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum621 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum621 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum621 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum621 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87038, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum622 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum622 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum622 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum622 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum622 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87039, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum623 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum623 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum623 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum623 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum623 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87040, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148184) =
      [(87038, 2), (87039, 2), (87040, 2)])

/-- Fully split scalar CSR row 148185, above 1119169. -/
theorem row_148185 : ordinaryPi (FullData.A.row (148185 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1119169) := ⟨Elkies28.K28Z039.datum628.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148185 : Fin 149155) 1119169
    Elkies28.K28Z039.datum628.translatedRoot Elkies28.K28Z039.datum629.translatedRoot Elkies28.K28Z039.datum630.translatedRoot
    Elkies28.K28Z039.datum628.exponent Elkies28.K28Z039.datum629.exponent Elkies28.K28Z039.datum630.exponent
    Elkies28.K28Z039.datum628.root Elkies28.K28Z039.datum629.root Elkies28.K28Z039.datum630.root
    87045 87046 87047
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum628 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum628 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum628 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum628 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum628 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87045, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum629 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum629 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum629 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum629 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum629 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87046, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum630 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum630 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum630 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum630 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum630 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87047, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148185) =
      [(87045, 2), (87046, 2), (87047, 2)])

/-- Fully split scalar CSR row 148186, above 1119227. -/
theorem row_148186 : ordinaryPi (FullData.A.row (148186 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1119227) := ⟨Elkies28.K28Z039.datum633.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148186 : Fin 149155) 1119227
    Elkies28.K28Z039.datum633.translatedRoot Elkies28.K28Z039.datum634.translatedRoot Elkies28.K28Z039.datum635.translatedRoot
    Elkies28.K28Z039.datum633.exponent Elkies28.K28Z039.datum634.exponent Elkies28.K28Z039.datum635.exponent
    Elkies28.K28Z039.datum633.root Elkies28.K28Z039.datum634.root Elkies28.K28Z039.datum635.root
    87050 87051 87052
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum633 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum633 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum633 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum633 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum633 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87050, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum634 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum634 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum634 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum634 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum634 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87051, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum635 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum635 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum635 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum635 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum635 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87052, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148186) =
      [(87050, 2), (87051, 2), (87052, 2)])

/-- Fully split scalar CSR row 148187, above 1119397. -/
theorem row_148187 : ordinaryPi (FullData.A.row (148187 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1119397) := ⟨Elkies28.K28Z039.datum642.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148187 : Fin 149155) 1119397
    Elkies28.K28Z039.datum642.translatedRoot Elkies28.K28Z039.datum643.translatedRoot Elkies28.K28Z039.datum644.translatedRoot
    Elkies28.K28Z039.datum642.exponent Elkies28.K28Z039.datum643.exponent Elkies28.K28Z039.datum644.exponent
    Elkies28.K28Z039.datum642.root Elkies28.K28Z039.datum643.root Elkies28.K28Z039.datum644.root
    87059 87060 87061
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum642 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum642 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum642 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum642 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum642 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87059, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum643 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum643 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum643 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum643 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum643 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87060, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum644 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum644 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum644 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum644 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum644 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87061, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148187) =
      [(87059, 2), (87060, 2), (87061, 2)])

/-- Fully split scalar CSR row 148188, above 1119449. -/
theorem row_148188 : ordinaryPi (FullData.A.row (148188 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1119449) := ⟨Elkies28.K28Z039.datum646.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148188 : Fin 149155) 1119449
    Elkies28.K28Z039.datum646.translatedRoot Elkies28.K28Z039.datum647.translatedRoot Elkies28.K28Z039.datum648.translatedRoot
    Elkies28.K28Z039.datum646.exponent Elkies28.K28Z039.datum647.exponent Elkies28.K28Z039.datum648.exponent
    Elkies28.K28Z039.datum646.root Elkies28.K28Z039.datum647.root Elkies28.K28Z039.datum648.root
    87063 87064 87065
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum646 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum646 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum646 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum646 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum646 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87063, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum647 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum647 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum647 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum647 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum647 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87064, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum648 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum648 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum648 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum648 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum648 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87065, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148188) =
      [(87063, 2), (87064, 2), (87065, 2)])

/-- Fully split scalar CSR row 148189, above 1119557. -/
theorem row_148189 : ordinaryPi (FullData.A.row (148189 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1119557) := ⟨Elkies28.K28Z039.datum650.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148189 : Fin 149155) 1119557
    Elkies28.K28Z039.datum650.translatedRoot Elkies28.K28Z039.datum651.translatedRoot Elkies28.K28Z039.datum652.translatedRoot
    Elkies28.K28Z039.datum650.exponent Elkies28.K28Z039.datum651.exponent Elkies28.K28Z039.datum652.exponent
    Elkies28.K28Z039.datum650.root Elkies28.K28Z039.datum651.root Elkies28.K28Z039.datum652.root
    87067 87068 87069
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum650 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum650 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum650 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum650 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum650 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87067, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum651 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum651 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum651 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum651 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum651 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87068, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum652 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum652 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum652 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum652 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum652 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87069, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148189) =
      [(87067, 2), (87068, 2), (87069, 2)])

/-- Fully split scalar CSR row 148190, above 1119793. -/
theorem row_148190 : ordinaryPi (FullData.A.row (148190 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1119793) := ⟨Elkies28.K28Z039.datum663.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148190 : Fin 149155) 1119793
    Elkies28.K28Z039.datum663.translatedRoot Elkies28.K28Z039.datum664.translatedRoot Elkies28.K28Z039.datum665.translatedRoot
    Elkies28.K28Z039.datum663.exponent Elkies28.K28Z039.datum664.exponent Elkies28.K28Z039.datum665.exponent
    Elkies28.K28Z039.datum663.root Elkies28.K28Z039.datum664.root Elkies28.K28Z039.datum665.root
    87080 87081 87082
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum663 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum663 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum663 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum663 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum663 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87080, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum664 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum664 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum664 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum664 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum664 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87081, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum665 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum665 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum665 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum665 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum665 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87082, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148190) =
      [(87080, 2), (87081, 2), (87082, 2)])

/-- Fully split scalar CSR row 148191, above 1119913. -/
theorem row_148191 : ordinaryPi (FullData.A.row (148191 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1119913) := ⟨Elkies28.K28Z039.datum673.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148191 : Fin 149155) 1119913
    Elkies28.K28Z039.datum673.translatedRoot Elkies28.K28Z039.datum674.translatedRoot Elkies28.K28Z039.datum675.translatedRoot
    Elkies28.K28Z039.datum673.exponent Elkies28.K28Z039.datum674.exponent Elkies28.K28Z039.datum675.exponent
    Elkies28.K28Z039.datum673.root Elkies28.K28Z039.datum674.root Elkies28.K28Z039.datum675.root
    87090 87091 87092
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum673 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum673 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum673 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum673 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum673 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87090, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum674 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum674 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum674 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum674 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum674 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum675 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum675 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum675 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum675 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum675 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87092, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148191) =
      [(87090, 2), (87091, 2), (87092, 2)])

/-- Fully split scalar CSR row 148192, above 1120313. -/
theorem row_148192 : ordinaryPi (FullData.A.row (148192 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1120313) := ⟨Elkies28.K28Z039.datum692.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148192 : Fin 149155) 1120313
    Elkies28.K28Z039.datum692.translatedRoot Elkies28.K28Z039.datum693.translatedRoot Elkies28.K28Z039.datum694.translatedRoot
    Elkies28.K28Z039.datum692.exponent Elkies28.K28Z039.datum693.exponent Elkies28.K28Z039.datum694.exponent
    Elkies28.K28Z039.datum692.root Elkies28.K28Z039.datum693.root Elkies28.K28Z039.datum694.root
    87109 87110 87111
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum692 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum692 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum692 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum692 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum692 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87109, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum693 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum693 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum693 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum693 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum693 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum694 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum694 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum694 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum694 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum694 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87111, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148192) =
      [(87109, 2), (87110, 2), (87111, 2)])

/-- Fully split scalar CSR row 148193, above 1120319. -/
theorem row_148193 : ordinaryPi (FullData.A.row (148193 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1120319) := ⟨Elkies28.K28Z039.datum695.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148193 : Fin 149155) 1120319
    Elkies28.K28Z039.datum695.translatedRoot Elkies28.K28Z039.datum696.translatedRoot Elkies28.K28Z039.datum697.translatedRoot
    Elkies28.K28Z039.datum695.exponent Elkies28.K28Z039.datum696.exponent Elkies28.K28Z039.datum697.exponent
    Elkies28.K28Z039.datum695.root Elkies28.K28Z039.datum696.root Elkies28.K28Z039.datum697.root
    87112 87113 87114
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum695 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum695 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum695 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum695 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum695 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87112, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum696 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum696 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum696 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum696 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum696 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87113, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum697 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum697 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum697 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum697 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum697 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87114, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148193) =
      [(87112, 2), (87113, 2), (87114, 2)])

/-- Fully split scalar CSR row 148194, above 1120501. -/
theorem row_148194 : ordinaryPi (FullData.A.row (148194 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1120501) := ⟨Elkies28.K28Z039.datum707.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148194 : Fin 149155) 1120501
    Elkies28.K28Z039.datum707.translatedRoot Elkies28.K28Z039.datum708.translatedRoot Elkies28.K28Z039.datum709.translatedRoot
    Elkies28.K28Z039.datum707.exponent Elkies28.K28Z039.datum708.exponent Elkies28.K28Z039.datum709.exponent
    Elkies28.K28Z039.datum707.root Elkies28.K28Z039.datum708.root Elkies28.K28Z039.datum709.root
    87124 87125 87126
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum707 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum707 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum707 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum707 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum707 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87124, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum708 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum708 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum708 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum708 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum708 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87125, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum709 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum709 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum709 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum709 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum709 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87126, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148194) =
      [(87124, 2), (87125, 2), (87126, 2)])

/-- Fully split scalar CSR row 148195, above 1120507. -/
theorem row_148195 : ordinaryPi (FullData.A.row (148195 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1120507) := ⟨Elkies28.K28Z039.datum710.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148195 : Fin 149155) 1120507
    Elkies28.K28Z039.datum710.translatedRoot Elkies28.K28Z039.datum711.translatedRoot Elkies28.K28Z039.datum712.translatedRoot
    Elkies28.K28Z039.datum710.exponent Elkies28.K28Z039.datum711.exponent Elkies28.K28Z039.datum712.exponent
    Elkies28.K28Z039.datum710.root Elkies28.K28Z039.datum711.root Elkies28.K28Z039.datum712.root
    87127 87128 87129
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum710 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum710 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum710 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum710 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum710 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87127, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum711 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum711 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum711 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum711 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum711 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87128, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum712 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum712 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum712 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum712 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum712 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87129, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148195) =
      [(87127, 2), (87128, 2), (87129, 2)])

/-- Fully split scalar CSR row 148196, above 1120633. -/
theorem row_148196 : ordinaryPi (FullData.A.row (148196 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1120633) := ⟨Elkies28.K28Z039.datum722.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148196 : Fin 149155) 1120633
    Elkies28.K28Z039.datum722.translatedRoot Elkies28.K28Z039.datum723.translatedRoot Elkies28.K28Z039.datum724.translatedRoot
    Elkies28.K28Z039.datum722.exponent Elkies28.K28Z039.datum723.exponent Elkies28.K28Z039.datum724.exponent
    Elkies28.K28Z039.datum722.root Elkies28.K28Z039.datum723.root Elkies28.K28Z039.datum724.root
    87139 87140 87141
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum722 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum722 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum722 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum722 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum722 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87139, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum723 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum723 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum723 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum723 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum723 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87140, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum724 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum724 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum724 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum724 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum724 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87141, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148196) =
      [(87139, 2), (87140, 2), (87141, 2)])

/-- Fully split scalar CSR row 148197, above 1120771. -/
theorem row_148197 : ordinaryPi (FullData.A.row (148197 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1120771) := ⟨Elkies28.K28Z039.datum734.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148197 : Fin 149155) 1120771
    Elkies28.K28Z039.datum734.translatedRoot Elkies28.K28Z039.datum735.translatedRoot Elkies28.K28Z039.datum736.translatedRoot
    Elkies28.K28Z039.datum734.exponent Elkies28.K28Z039.datum735.exponent Elkies28.K28Z039.datum736.exponent
    Elkies28.K28Z039.datum734.root Elkies28.K28Z039.datum735.root Elkies28.K28Z039.datum736.root
    87151 87152 87153
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum734 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum734 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum734 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum734 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum734 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87151, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum735 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum735 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum735 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum735 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum735 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87152, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum736 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum736 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum736 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum736 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum736 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87153, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148197) =
      [(87151, 2), (87152, 2), (87153, 2)])

/-- Fully split scalar CSR row 148198, above 1120957. -/
theorem row_148198 : ordinaryPi (FullData.A.row (148198 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1120957) := ⟨Elkies28.K28Z039.datum747.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148198 : Fin 149155) 1120957
    Elkies28.K28Z039.datum747.translatedRoot Elkies28.K28Z039.datum748.translatedRoot Elkies28.K28Z039.datum749.translatedRoot
    Elkies28.K28Z039.datum747.exponent Elkies28.K28Z039.datum748.exponent Elkies28.K28Z039.datum749.exponent
    Elkies28.K28Z039.datum747.root Elkies28.K28Z039.datum748.root Elkies28.K28Z039.datum749.root
    87164 87165 87166
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum747 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum747 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum747 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum747 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum747 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87164, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum748 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum748 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum748 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum748 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum748 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87165, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum749 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum749 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum749 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum749 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum749 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87166, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148198) =
      [(87164, 2), (87165, 2), (87166, 2)])

/-- Fully split scalar CSR row 148199, above 1120969. -/
theorem row_148199 : ordinaryPi (FullData.A.row (148199 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1120969) := ⟨Elkies28.K28Z039.datum750.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148199 : Fin 149155) 1120969
    Elkies28.K28Z039.datum750.translatedRoot Elkies28.K28Z039.datum751.translatedRoot Elkies28.K28Z039.datum752.translatedRoot
    Elkies28.K28Z039.datum750.exponent Elkies28.K28Z039.datum751.exponent Elkies28.K28Z039.datum752.exponent
    Elkies28.K28Z039.datum750.root Elkies28.K28Z039.datum751.root Elkies28.K28Z039.datum752.root
    87167 87168 87169
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum750 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum750 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum750 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum750 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum750 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87167, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum751 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum751 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum751 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum751 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum751 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87168, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum752 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum752 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum752 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum752 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum752 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87169, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148199) =
      [(87167, 2), (87168, 2), (87169, 2)])

/-- Fully split scalar CSR row 148200, above 1120993. -/
theorem row_148200 : ordinaryPi (FullData.A.row (148200 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1120993) := ⟨Elkies28.K28Z039.datum753.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148200 : Fin 149155) 1120993
    Elkies28.K28Z039.datum753.translatedRoot Elkies28.K28Z039.datum754.translatedRoot Elkies28.K28Z039.datum755.translatedRoot
    Elkies28.K28Z039.datum753.exponent Elkies28.K28Z039.datum754.exponent Elkies28.K28Z039.datum755.exponent
    Elkies28.K28Z039.datum753.root Elkies28.K28Z039.datum754.root Elkies28.K28Z039.datum755.root
    87170 87171 87172
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum753 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum753 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum753 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum753 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum753 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87170, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum754 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum754 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum754 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum754 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum754 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87171, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum755 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum755 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum755 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum755 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum755 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87172, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148200) =
      [(87170, 2), (87171, 2), (87172, 2)])

/-- Fully split scalar CSR row 148201, above 1121033. -/
theorem row_148201 : ordinaryPi (FullData.A.row (148201 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1121033) := ⟨Elkies28.K28Z039.datum757.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148201 : Fin 149155) 1121033
    Elkies28.K28Z039.datum757.translatedRoot Elkies28.K28Z039.datum758.translatedRoot Elkies28.K28Z039.datum759.translatedRoot
    Elkies28.K28Z039.datum757.exponent Elkies28.K28Z039.datum758.exponent Elkies28.K28Z039.datum759.exponent
    Elkies28.K28Z039.datum757.root Elkies28.K28Z039.datum758.root Elkies28.K28Z039.datum759.root
    87174 87175 87176
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum757 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum757 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum757 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum757 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum757 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87174, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum758 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum758 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum758 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum758 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum758 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87175, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum759 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum759 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum759 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum759 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum759 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87176, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148201) =
      [(87174, 2), (87175, 2), (87176, 2)])

/-- Fully split scalar CSR row 148202, above 1121191. -/
theorem row_148202 : ordinaryPi (FullData.A.row (148202 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1121191) := ⟨Elkies28.K28Z039.datum766.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148202 : Fin 149155) 1121191
    Elkies28.K28Z039.datum766.translatedRoot Elkies28.K28Z039.datum767.translatedRoot Elkies28.K28Z039.datum768.translatedRoot
    Elkies28.K28Z039.datum766.exponent Elkies28.K28Z039.datum767.exponent Elkies28.K28Z039.datum768.exponent
    Elkies28.K28Z039.datum766.root Elkies28.K28Z039.datum767.root Elkies28.K28Z039.datum768.root
    87183 87184 87185
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum766 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum766 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum766 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum766 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum766 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87183, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum767 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum767 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum767 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum767 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum767 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87184, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum768 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum768 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum768 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum768 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum768 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87185, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148202) =
      [(87183, 2), (87184, 2), (87185, 2)])

/-- Fully split scalar CSR row 148203, above 1121257. -/
theorem row_148203 : ordinaryPi (FullData.A.row (148203 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1121257) := ⟨Elkies28.K28Z039.datum770.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148203 : Fin 149155) 1121257
    Elkies28.K28Z039.datum770.translatedRoot Elkies28.K28Z039.datum771.translatedRoot Elkies28.K28Z039.datum772.translatedRoot
    Elkies28.K28Z039.datum770.exponent Elkies28.K28Z039.datum771.exponent Elkies28.K28Z039.datum772.exponent
    Elkies28.K28Z039.datum770.root Elkies28.K28Z039.datum771.root Elkies28.K28Z039.datum772.root
    87187 87188 87189
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum770 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum770 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum770 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum770 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum770 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87187, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum771 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum771 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum771 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum771 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum771 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87188, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum772 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum772 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum772 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum772 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum772 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87189, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148203) =
      [(87187, 2), (87188, 2), (87189, 2)])

/-- Fully split scalar CSR row 148204, above 1121423. -/
theorem row_148204 : ordinaryPi (FullData.A.row (148204 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1121423) := ⟨Elkies28.K28Z039.datum780.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148204 : Fin 149155) 1121423
    Elkies28.K28Z039.datum780.translatedRoot Elkies28.K28Z039.datum781.translatedRoot Elkies28.K28Z039.datum782.translatedRoot
    Elkies28.K28Z039.datum780.exponent Elkies28.K28Z039.datum781.exponent Elkies28.K28Z039.datum782.exponent
    Elkies28.K28Z039.datum780.root Elkies28.K28Z039.datum781.root Elkies28.K28Z039.datum782.root
    87197 87198 87199
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum780 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum780 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum780 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum780 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum780 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87197, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum781 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum781 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum781 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum781 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum781 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87198, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum782 ∈ Elkies28.K28C435.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum782 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum782 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum782 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum782 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87199, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148204) =
      [(87197, 2), (87198, 2), (87199, 2)])

/-- Fully split scalar CSR row 148205, above 1121689. -/
theorem row_148205 : ordinaryPi (FullData.A.row (148205 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1121689) := ⟨Elkies28.K28Z039.datum793.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148205 : Fin 149155) 1121689
    Elkies28.K28Z039.datum793.translatedRoot Elkies28.K28Z039.datum794.translatedRoot Elkies28.K28Z039.datum795.translatedRoot
    Elkies28.K28Z039.datum793.exponent Elkies28.K28Z039.datum794.exponent Elkies28.K28Z039.datum795.exponent
    Elkies28.K28Z039.datum793.root Elkies28.K28Z039.datum794.root Elkies28.K28Z039.datum795.root
    87210 87211 87212
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum793 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum793 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum793 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum793 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum793 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87210, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum794 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum794 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum794 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum794 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum794 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87211, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum795 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum795 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum795 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum795 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum795 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87212, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148205) =
      [(87210, 2), (87211, 2), (87212, 2)])

/-- Fully split scalar CSR row 148206, above 1121693. -/
theorem row_148206 : ordinaryPi (FullData.A.row (148206 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1121693) := ⟨Elkies28.K28Z039.datum796.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148206 : Fin 149155) 1121693
    Elkies28.K28Z039.datum796.translatedRoot Elkies28.K28Z039.datum797.translatedRoot Elkies28.K28Z039.datum798.translatedRoot
    Elkies28.K28Z039.datum796.exponent Elkies28.K28Z039.datum797.exponent Elkies28.K28Z039.datum798.exponent
    Elkies28.K28Z039.datum796.root Elkies28.K28Z039.datum797.root Elkies28.K28Z039.datum798.root
    87213 87214 87215
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum796 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum796 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum796 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum796 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum796 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87213, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum797 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum797 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum797 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum797 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum797 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum798 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum798 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum798 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum798 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum798 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87215, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148206) =
      [(87213, 2), (87214, 2), (87215, 2)])

/-- Fully split scalar CSR row 148207, above 1121867. -/
theorem row_148207 : ordinaryPi (FullData.A.row (148207 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1121867) := ⟨Elkies28.K28Z039.datum803.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148207 : Fin 149155) 1121867
    Elkies28.K28Z039.datum803.translatedRoot Elkies28.K28Z039.datum804.translatedRoot Elkies28.K28Z039.datum805.translatedRoot
    Elkies28.K28Z039.datum803.exponent Elkies28.K28Z039.datum804.exponent Elkies28.K28Z039.datum805.exponent
    Elkies28.K28Z039.datum803.root Elkies28.K28Z039.datum804.root Elkies28.K28Z039.datum805.root
    87220 87221 87222
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum803 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum803 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum803 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum803 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum803 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87220, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum804 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum804 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum804 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum804 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum804 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum805 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum805 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum805 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum805 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum805 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87222, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148207) =
      [(87220, 2), (87221, 2), (87222, 2)])

/-- Fully split scalar CSR row 148208, above 1122029. -/
theorem row_148208 : ordinaryPi (FullData.A.row (148208 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1122029) := ⟨Elkies28.K28Z039.datum808.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148208 : Fin 149155) 1122029
    Elkies28.K28Z039.datum808.translatedRoot Elkies28.K28Z039.datum809.translatedRoot Elkies28.K28Z039.datum810.translatedRoot
    Elkies28.K28Z039.datum808.exponent Elkies28.K28Z039.datum809.exponent Elkies28.K28Z039.datum810.exponent
    Elkies28.K28Z039.datum808.root Elkies28.K28Z039.datum809.root Elkies28.K28Z039.datum810.root
    87225 87226 87227
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum808 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum808 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum808 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum808 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum808 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87225, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum809 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum809 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum809 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum809 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum809 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87226, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum810 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum810 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum810 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum810 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum810 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87227, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148208) =
      [(87225, 2), (87226, 2), (87227, 2)])

/-- Fully split scalar CSR row 148209, above 1122071. -/
theorem row_148209 : ordinaryPi (FullData.A.row (148209 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1122071) := ⟨Elkies28.K28Z039.datum812.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148209 : Fin 149155) 1122071
    Elkies28.K28Z039.datum812.translatedRoot Elkies28.K28Z039.datum813.translatedRoot Elkies28.K28Z039.datum814.translatedRoot
    Elkies28.K28Z039.datum812.exponent Elkies28.K28Z039.datum813.exponent Elkies28.K28Z039.datum814.exponent
    Elkies28.K28Z039.datum812.root Elkies28.K28Z039.datum813.root Elkies28.K28Z039.datum814.root
    87229 87230 87231
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum812 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum812 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum812 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum812 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum812 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87229, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum813 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum813 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum813 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum813 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum813 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87230, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum814 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum814 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum814 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum814 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum814 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87231, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148209) =
      [(87229, 2), (87230, 2), (87231, 2)])

/-- Fully split scalar CSR row 148210, above 1122263. -/
theorem row_148210 : ordinaryPi (FullData.A.row (148210 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1122263) := ⟨Elkies28.K28Z039.datum822.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148210 : Fin 149155) 1122263
    Elkies28.K28Z039.datum822.translatedRoot Elkies28.K28Z039.datum823.translatedRoot Elkies28.K28Z039.datum824.translatedRoot
    Elkies28.K28Z039.datum822.exponent Elkies28.K28Z039.datum823.exponent Elkies28.K28Z039.datum824.exponent
    Elkies28.K28Z039.datum822.root Elkies28.K28Z039.datum823.root Elkies28.K28Z039.datum824.root
    87239 87240 87241
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum822 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum822 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum822 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum822 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum822 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87239, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum823 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum823 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum823 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum823 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum823 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87240, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum824 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum824 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum824 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum824 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum824 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87241, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148210) =
      [(87239, 2), (87240, 2), (87241, 2)])

/-- Fully split scalar CSR row 148211, above 1122389. -/
theorem row_148211 : ordinaryPi (FullData.A.row (148211 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1122389) := ⟨Elkies28.K28Z039.datum830.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148211 : Fin 149155) 1122389
    Elkies28.K28Z039.datum830.translatedRoot Elkies28.K28Z039.datum831.translatedRoot Elkies28.K28Z039.datum832.translatedRoot
    Elkies28.K28Z039.datum830.exponent Elkies28.K28Z039.datum831.exponent Elkies28.K28Z039.datum832.exponent
    Elkies28.K28Z039.datum830.root Elkies28.K28Z039.datum831.root Elkies28.K28Z039.datum832.root
    87247 87248 87249
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum830 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum830 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum830 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum830 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum830 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87247, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum831 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum831 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum831 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum831 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum831 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87248, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum832 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum832 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum832 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum832 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum832 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87249, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148211) =
      [(87247, 2), (87248, 2), (87249, 2)])

/-- Fully split scalar CSR row 148212, above 1122419. -/
theorem row_148212 : ordinaryPi (FullData.A.row (148212 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1122419) := ⟨Elkies28.K28Z039.datum833.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148212 : Fin 149155) 1122419
    Elkies28.K28Z039.datum833.translatedRoot Elkies28.K28Z039.datum834.translatedRoot Elkies28.K28Z039.datum835.translatedRoot
    Elkies28.K28Z039.datum833.exponent Elkies28.K28Z039.datum834.exponent Elkies28.K28Z039.datum835.exponent
    Elkies28.K28Z039.datum833.root Elkies28.K28Z039.datum834.root Elkies28.K28Z039.datum835.root
    87250 87251 87252
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum833 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum833 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum833 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum833 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum833 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87250, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum834 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum834 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum834 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum834 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum834 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87251, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum835 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum835 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum835 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum835 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum835 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87252, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148212) =
      [(87250, 2), (87251, 2), (87252, 2)])

/-- Fully split scalar CSR row 148213, above 1122437. -/
theorem row_148213 : ordinaryPi (FullData.A.row (148213 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1122437) := ⟨Elkies28.K28Z039.datum838.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148213 : Fin 149155) 1122437
    Elkies28.K28Z039.datum838.translatedRoot Elkies28.K28Z039.datum839.translatedRoot Elkies28.K28Z039.datum840.translatedRoot
    Elkies28.K28Z039.datum838.exponent Elkies28.K28Z039.datum839.exponent Elkies28.K28Z039.datum840.exponent
    Elkies28.K28Z039.datum838.root Elkies28.K28Z039.datum839.root Elkies28.K28Z039.datum840.root
    87255 87256 87257
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum838 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum838 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum838 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum838 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum838 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87255, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum839 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum839 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum839 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum839 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum839 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87256, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum840 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum840 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum840 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum840 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum840 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87257, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148213) =
      [(87255, 2), (87256, 2), (87257, 2)])

/-- Fully split scalar CSR row 148214, above 1122481. -/
theorem row_148214 : ordinaryPi (FullData.A.row (148214 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1122481) := ⟨Elkies28.K28Z039.datum842.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148214 : Fin 149155) 1122481
    Elkies28.K28Z039.datum842.translatedRoot Elkies28.K28Z039.datum843.translatedRoot Elkies28.K28Z039.datum844.translatedRoot
    Elkies28.K28Z039.datum842.exponent Elkies28.K28Z039.datum843.exponent Elkies28.K28Z039.datum844.exponent
    Elkies28.K28Z039.datum842.root Elkies28.K28Z039.datum843.root Elkies28.K28Z039.datum844.root
    87259 87260 87261
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum842 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum842 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum842 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum842 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum842 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87259, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum843 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum843 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum843 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum843 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum843 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87260, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum844 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum844 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum844 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum844 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum844 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87261, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148214) =
      [(87259, 2), (87260, 2), (87261, 2)])

/-- Fully split scalar CSR row 148215, above 1122529. -/
theorem row_148215 : ordinaryPi (FullData.A.row (148215 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1122529) := ⟨Elkies28.K28Z039.datum846.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148215 : Fin 149155) 1122529
    Elkies28.K28Z039.datum846.translatedRoot Elkies28.K28Z039.datum847.translatedRoot Elkies28.K28Z039.datum848.translatedRoot
    Elkies28.K28Z039.datum846.exponent Elkies28.K28Z039.datum847.exponent Elkies28.K28Z039.datum848.exponent
    Elkies28.K28Z039.datum846.root Elkies28.K28Z039.datum847.root Elkies28.K28Z039.datum848.root
    87263 87264 87265
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum846 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum846 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum846 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum846 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum846 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87263, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum847 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum847 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum847 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum847 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum847 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87264, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum848 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum848 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum848 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum848 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum848 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87265, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148215) =
      [(87263, 2), (87264, 2), (87265, 2)])

/-- Fully split scalar CSR row 148216, above 1122533. -/
theorem row_148216 : ordinaryPi (FullData.A.row (148216 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1122533) := ⟨Elkies28.K28Z039.datum849.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148216 : Fin 149155) 1122533
    Elkies28.K28Z039.datum849.translatedRoot Elkies28.K28Z039.datum850.translatedRoot Elkies28.K28Z039.datum851.translatedRoot
    Elkies28.K28Z039.datum849.exponent Elkies28.K28Z039.datum850.exponent Elkies28.K28Z039.datum851.exponent
    Elkies28.K28Z039.datum849.root Elkies28.K28Z039.datum850.root Elkies28.K28Z039.datum851.root
    87266 87267 87268
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum849 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum849 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum849 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum849 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum849 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87266, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum850 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum850 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum850 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum850 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum850 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87267, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum851 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum851 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum851 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum851 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum851 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87268, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148216) =
      [(87266, 2), (87267, 2), (87268, 2)])

/-- Fully split scalar CSR row 148217, above 1122647. -/
theorem row_148217 : ordinaryPi (FullData.A.row (148217 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1122647) := ⟨Elkies28.K28Z039.datum857.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148217 : Fin 149155) 1122647
    Elkies28.K28Z039.datum857.translatedRoot Elkies28.K28Z039.datum858.translatedRoot Elkies28.K28Z039.datum859.translatedRoot
    Elkies28.K28Z039.datum857.exponent Elkies28.K28Z039.datum858.exponent Elkies28.K28Z039.datum859.exponent
    Elkies28.K28Z039.datum857.root Elkies28.K28Z039.datum858.root Elkies28.K28Z039.datum859.root
    87274 87275 87276
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum857 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum857 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum857 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum857 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum857 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87274, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum858 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum858 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum858 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum858 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum858 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87275, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum859 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum859 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum859 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum859 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum859 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87276, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148217) =
      [(87274, 2), (87275, 2), (87276, 2)])

/-- Fully split scalar CSR row 148218, above 1122721. -/
theorem row_148218 : ordinaryPi (FullData.A.row (148218 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1122721) := ⟨Elkies28.K28Z039.datum862.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148218 : Fin 149155) 1122721
    Elkies28.K28Z039.datum862.translatedRoot Elkies28.K28Z039.datum863.translatedRoot Elkies28.K28Z039.datum864.translatedRoot
    Elkies28.K28Z039.datum862.exponent Elkies28.K28Z039.datum863.exponent Elkies28.K28Z039.datum864.exponent
    Elkies28.K28Z039.datum862.root Elkies28.K28Z039.datum863.root Elkies28.K28Z039.datum864.root
    87279 87280 87281
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum862 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum862 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum862 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum862 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum862 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87279, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum863 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum863 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum863 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum863 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum863 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87280, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum864 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum864 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum864 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum864 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum864 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87281, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148218) =
      [(87279, 2), (87280, 2), (87281, 2)])

/-- Fully split scalar CSR row 148219, above 1122857. -/
theorem row_148219 : ordinaryPi (FullData.A.row (148219 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1122857) := ⟨Elkies28.K28Z039.datum867.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148219 : Fin 149155) 1122857
    Elkies28.K28Z039.datum867.translatedRoot Elkies28.K28Z039.datum868.translatedRoot Elkies28.K28Z039.datum869.translatedRoot
    Elkies28.K28Z039.datum867.exponent Elkies28.K28Z039.datum868.exponent Elkies28.K28Z039.datum869.exponent
    Elkies28.K28Z039.datum867.root Elkies28.K28Z039.datum868.root Elkies28.K28Z039.datum869.root
    87284 87285 87286
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum867 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum867 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum867 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum867 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum867 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87284, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum868 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum868 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum868 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum868 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum868 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87285, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum869 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum869 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum869 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum869 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum869 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87286, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148219) =
      [(87284, 2), (87285, 2), (87286, 2)])

/-- Fully split scalar CSR row 148220, above 1122941. -/
theorem row_148220 : ordinaryPi (FullData.A.row (148220 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1122941) := ⟨Elkies28.K28Z039.datum871.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148220 : Fin 149155) 1122941
    Elkies28.K28Z039.datum871.translatedRoot Elkies28.K28Z039.datum872.translatedRoot Elkies28.K28Z039.datum873.translatedRoot
    Elkies28.K28Z039.datum871.exponent Elkies28.K28Z039.datum872.exponent Elkies28.K28Z039.datum873.exponent
    Elkies28.K28Z039.datum871.root Elkies28.K28Z039.datum872.root Elkies28.K28Z039.datum873.root
    87288 87289 87290
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum871 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum871 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum871 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum871 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum871 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87288, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum872 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum872 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum872 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum872 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum872 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87289, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum873 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum873 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum873 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum873 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum873 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87290, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148220) =
      [(87288, 2), (87289, 2), (87290, 2)])

/-- Fully split scalar CSR row 148221, above 1123267. -/
theorem row_148221 : ordinaryPi (FullData.A.row (148221 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1123267) := ⟨Elkies28.K28Z039.datum883.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148221 : Fin 149155) 1123267
    Elkies28.K28Z039.datum883.translatedRoot Elkies28.K28Z039.datum884.translatedRoot Elkies28.K28Z039.datum885.translatedRoot
    Elkies28.K28Z039.datum883.exponent Elkies28.K28Z039.datum884.exponent Elkies28.K28Z039.datum885.exponent
    Elkies28.K28Z039.datum883.root Elkies28.K28Z039.datum884.root Elkies28.K28Z039.datum885.root
    87300 87301 87302
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum883 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum883 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum883 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum883 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum883 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87300, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum884 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum884 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum884 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum884 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum884 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87301, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum885 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum885 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum885 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum885 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum885 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87302, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148221) =
      [(87300, 2), (87301, 2), (87302, 2)])

/-- Fully split scalar CSR row 148222, above 1123319. -/
theorem row_148222 : ordinaryPi (FullData.A.row (148222 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1123319) := ⟨Elkies28.K28Z039.datum889.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148222 : Fin 149155) 1123319
    Elkies28.K28Z039.datum889.translatedRoot Elkies28.K28Z039.datum890.translatedRoot Elkies28.K28Z039.datum891.translatedRoot
    Elkies28.K28Z039.datum889.exponent Elkies28.K28Z039.datum890.exponent Elkies28.K28Z039.datum891.exponent
    Elkies28.K28Z039.datum889.root Elkies28.K28Z039.datum890.root Elkies28.K28Z039.datum891.root
    87306 87307 87308
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum889 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum889 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum889 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum889 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum889 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87306, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum890 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum890 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum890 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum890 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum890 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87307, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum891 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum891 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum891 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum891 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum891 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87308, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148222) =
      [(87306, 2), (87307, 2), (87308, 2)])

/-- Fully split scalar CSR row 148223, above 1123327. -/
theorem row_148223 : ordinaryPi (FullData.A.row (148223 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1123327) := ⟨Elkies28.K28Z039.datum892.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148223 : Fin 149155) 1123327
    Elkies28.K28Z039.datum892.translatedRoot Elkies28.K28Z039.datum893.translatedRoot Elkies28.K28Z039.datum894.translatedRoot
    Elkies28.K28Z039.datum892.exponent Elkies28.K28Z039.datum893.exponent Elkies28.K28Z039.datum894.exponent
    Elkies28.K28Z039.datum892.root Elkies28.K28Z039.datum893.root Elkies28.K28Z039.datum894.root
    87309 87310 87311
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum892 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum892 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum892 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum892 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum892 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87309, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum893 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum893 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum893 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum893 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum893 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87310, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum894 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum894 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum894 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum894 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum894 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87311, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148223) =
      [(87309, 2), (87310, 2), (87311, 2)])

/-- Fully split scalar CSR row 148224, above 1123403. -/
theorem row_148224 : ordinaryPi (FullData.A.row (148224 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1123403) := ⟨Elkies28.K28Z039.datum898.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148224 : Fin 149155) 1123403
    Elkies28.K28Z039.datum898.translatedRoot Elkies28.K28Z039.datum899.translatedRoot Elkies28.K28Z039.datum900.translatedRoot
    Elkies28.K28Z039.datum898.exponent Elkies28.K28Z039.datum899.exponent Elkies28.K28Z039.datum900.exponent
    Elkies28.K28Z039.datum898.root Elkies28.K28Z039.datum899.root Elkies28.K28Z039.datum900.root
    87315 87316 87317
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum898 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum898 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum898 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum898 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum898 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87315, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum899 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum899 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum899 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum899 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum899 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87316, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum900 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum900 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum900 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum900 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum900 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87317, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148224) =
      [(87315, 2), (87316, 2), (87317, 2)])

/-- Fully split scalar CSR row 148225, above 1123487. -/
theorem row_148225 : ordinaryPi (FullData.A.row (148225 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1123487) := ⟨Elkies28.K28Z039.datum905.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148225 : Fin 149155) 1123487
    Elkies28.K28Z039.datum905.translatedRoot Elkies28.K28Z039.datum906.translatedRoot Elkies28.K28Z039.datum907.translatedRoot
    Elkies28.K28Z039.datum905.exponent Elkies28.K28Z039.datum906.exponent Elkies28.K28Z039.datum907.exponent
    Elkies28.K28Z039.datum905.root Elkies28.K28Z039.datum906.root Elkies28.K28Z039.datum907.root
    87322 87323 87324
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum905 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum905 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum905 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum905 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum905 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87322, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum906 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum906 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum906 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum906 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum906 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87323, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum907 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum907 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum907 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum907 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum907 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87324, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148225) =
      [(87322, 2), (87323, 2), (87324, 2)])

/-- Fully split scalar CSR row 148226, above 1123567. -/
theorem row_148226 : ordinaryPi (FullData.A.row (148226 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1123567) := ⟨Elkies28.K28Z039.datum912.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148226 : Fin 149155) 1123567
    Elkies28.K28Z039.datum912.translatedRoot Elkies28.K28Z039.datum913.translatedRoot Elkies28.K28Z039.datum914.translatedRoot
    Elkies28.K28Z039.datum912.exponent Elkies28.K28Z039.datum913.exponent Elkies28.K28Z039.datum914.exponent
    Elkies28.K28Z039.datum912.root Elkies28.K28Z039.datum913.root Elkies28.K28Z039.datum914.root
    87329 87330 87331
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum912 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum912 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum912 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum912 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum912 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87329, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum913 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum913 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum913 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum913 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum913 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87330, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum914 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum914 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum914 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum914 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum914 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87331, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148226) =
      [(87329, 2), (87330, 2), (87331, 2)])

/-- Fully split scalar CSR row 148227, above 1123597. -/
theorem row_148227 : ordinaryPi (FullData.A.row (148227 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1123597) := ⟨Elkies28.K28Z039.datum916.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148227 : Fin 149155) 1123597
    Elkies28.K28Z039.datum916.translatedRoot Elkies28.K28Z039.datum917.translatedRoot Elkies28.K28Z039.datum918.translatedRoot
    Elkies28.K28Z039.datum916.exponent Elkies28.K28Z039.datum917.exponent Elkies28.K28Z039.datum918.exponent
    Elkies28.K28Z039.datum916.root Elkies28.K28Z039.datum917.root Elkies28.K28Z039.datum918.root
    87333 87334 87335
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum916 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum916 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum916 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum916 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum916 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87333, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum917 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum917 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum917 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum917 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum917 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87334, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum918 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum918 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum918 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum918 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum918 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87335, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148227) =
      [(87333, 2), (87334, 2), (87335, 2)])

/-- Fully split scalar CSR row 148228, above 1123651. -/
theorem row_148228 : ordinaryPi (FullData.A.row (148228 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1123651) := ⟨Elkies28.K28Z039.datum922.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148228 : Fin 149155) 1123651
    Elkies28.K28Z039.datum922.translatedRoot Elkies28.K28Z039.datum923.translatedRoot Elkies28.K28Z039.datum924.translatedRoot
    Elkies28.K28Z039.datum922.exponent Elkies28.K28Z039.datum923.exponent Elkies28.K28Z039.datum924.exponent
    Elkies28.K28Z039.datum922.root Elkies28.K28Z039.datum923.root Elkies28.K28Z039.datum924.root
    87339 87340 87341
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum922 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum922 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum922 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum922 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum922 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87339, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum923 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum923 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum923 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum923 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum923 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87340, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum924 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum924 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum924 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum924 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum924 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87341, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148228) =
      [(87339, 2), (87340, 2), (87341, 2)])

/-- Fully split scalar CSR row 148229, above 1123699. -/
theorem row_148229 : ordinaryPi (FullData.A.row (148229 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1123699) := ⟨Elkies28.K28Z039.datum928.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148229 : Fin 149155) 1123699
    Elkies28.K28Z039.datum928.translatedRoot Elkies28.K28Z039.datum929.translatedRoot Elkies28.K28Z039.datum930.translatedRoot
    Elkies28.K28Z039.datum928.exponent Elkies28.K28Z039.datum929.exponent Elkies28.K28Z039.datum930.exponent
    Elkies28.K28Z039.datum928.root Elkies28.K28Z039.datum929.root Elkies28.K28Z039.datum930.root
    87345 87346 87347
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum928 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum928 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum928 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum928 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum928 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87345, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum929 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum929 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum929 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum929 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum929 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87346, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum930 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum930 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum930 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum930 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum930 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87347, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148229) =
      [(87345, 2), (87346, 2), (87347, 2)])

/-- Fully split scalar CSR row 148230, above 1123729. -/
theorem row_148230 : ordinaryPi (FullData.A.row (148230 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1123729) := ⟨Elkies28.K28Z039.datum932.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148230 : Fin 149155) 1123729
    Elkies28.K28Z039.datum932.translatedRoot Elkies28.K28Z039.datum933.translatedRoot Elkies28.K28Z039.datum934.translatedRoot
    Elkies28.K28Z039.datum932.exponent Elkies28.K28Z039.datum933.exponent Elkies28.K28Z039.datum934.exponent
    Elkies28.K28Z039.datum932.root Elkies28.K28Z039.datum933.root Elkies28.K28Z039.datum934.root
    87349 87350 87351
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum932 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum932 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum932 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum932 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum932 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87349, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum933 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum933 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum933 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum933 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum933 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87350, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum934 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum934 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum934 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum934 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum934 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87351, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148230) =
      [(87349, 2), (87350, 2), (87351, 2)])

/-- Fully split scalar CSR row 148231, above 1123943. -/
theorem row_148231 : ordinaryPi (FullData.A.row (148231 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1123943) := ⟨Elkies28.K28Z039.datum942.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148231 : Fin 149155) 1123943
    Elkies28.K28Z039.datum942.translatedRoot Elkies28.K28Z039.datum943.translatedRoot Elkies28.K28Z039.datum944.translatedRoot
    Elkies28.K28Z039.datum942.exponent Elkies28.K28Z039.datum943.exponent Elkies28.K28Z039.datum944.exponent
    Elkies28.K28Z039.datum942.root Elkies28.K28Z039.datum943.root Elkies28.K28Z039.datum944.root
    87359 87360 87361
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum942 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum942 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum942 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum942 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum942 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87359, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum943 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum943 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum943 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum943 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum943 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87360, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum944 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum944 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum944 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum944 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum944 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87361, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148231) =
      [(87359, 2), (87360, 2), (87361, 2)])

/-- Fully split scalar CSR row 148232, above 1124041. -/
theorem row_148232 : ordinaryPi (FullData.A.row (148232 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1124041) := ⟨Elkies28.K28Z039.datum947.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148232 : Fin 149155) 1124041
    Elkies28.K28Z039.datum947.translatedRoot Elkies28.K28Z039.datum948.translatedRoot Elkies28.K28Z039.datum949.translatedRoot
    Elkies28.K28Z039.datum947.exponent Elkies28.K28Z039.datum948.exponent Elkies28.K28Z039.datum949.exponent
    Elkies28.K28Z039.datum947.root Elkies28.K28Z039.datum948.root Elkies28.K28Z039.datum949.root
    87364 87365 87366
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum947 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum947 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum947 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum947 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum947 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87364, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum948 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum948 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum948 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum948 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum948 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87365, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum949 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum949 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum949 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum949 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum949 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87366, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148232) =
      [(87364, 2), (87365, 2), (87366, 2)])

/-- Fully split scalar CSR row 148233, above 1124113. -/
theorem row_148233 : ordinaryPi (FullData.A.row (148233 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1124113) := ⟨Elkies28.K28Z039.datum953.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148233 : Fin 149155) 1124113
    Elkies28.K28Z039.datum953.translatedRoot Elkies28.K28Z039.datum954.translatedRoot Elkies28.K28Z039.datum955.translatedRoot
    Elkies28.K28Z039.datum953.exponent Elkies28.K28Z039.datum954.exponent Elkies28.K28Z039.datum955.exponent
    Elkies28.K28Z039.datum953.root Elkies28.K28Z039.datum954.root Elkies28.K28Z039.datum955.root
    87370 87371 87372
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum953 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum953 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum953 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum953 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum953 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87370, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum954 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum954 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum954 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum954 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum954 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87371, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum955 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum955 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum955 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum955 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum955 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87372, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148233) =
      [(87370, 2), (87371, 2), (87372, 2)])

/-- Fully split scalar CSR row 148234, above 1124293. -/
theorem row_148234 : ordinaryPi (FullData.A.row (148234 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1124293) := ⟨Elkies28.K28Z039.datum963.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148234 : Fin 149155) 1124293
    Elkies28.K28Z039.datum963.translatedRoot Elkies28.K28Z039.datum964.translatedRoot Elkies28.K28Z039.datum965.translatedRoot
    Elkies28.K28Z039.datum963.exponent Elkies28.K28Z039.datum964.exponent Elkies28.K28Z039.datum965.exponent
    Elkies28.K28Z039.datum963.root Elkies28.K28Z039.datum964.root Elkies28.K28Z039.datum965.root
    87380 87381 87382
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum963 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum963 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum963 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum963 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum963 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87380, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum964 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum964 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum964 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum964 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum964 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87381, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum965 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum965 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum965 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum965 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum965 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87382, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148234) =
      [(87380, 2), (87381, 2), (87382, 2)])

/-- Fully split scalar CSR row 148235, above 1124429. -/
theorem row_148235 : ordinaryPi (FullData.A.row (148235 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1124429) := ⟨Elkies28.K28Z039.datum973.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148235 : Fin 149155) 1124429
    Elkies28.K28Z039.datum973.translatedRoot Elkies28.K28Z039.datum974.translatedRoot Elkies28.K28Z039.datum975.translatedRoot
    Elkies28.K28Z039.datum973.exponent Elkies28.K28Z039.datum974.exponent Elkies28.K28Z039.datum975.exponent
    Elkies28.K28Z039.datum973.root Elkies28.K28Z039.datum974.root Elkies28.K28Z039.datum975.root
    87390 87391 87392
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum973 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum973 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum973 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum973 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum973 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87390, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum974 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum974 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum974 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum974 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum974 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87391, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum975 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum975 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum975 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum975 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum975 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87392, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148235) =
      [(87390, 2), (87391, 2), (87392, 2)])

/-- Fully split scalar CSR row 148236, above 1124443. -/
theorem row_148236 : ordinaryPi (FullData.A.row (148236 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1124443) := ⟨Elkies28.K28Z039.datum977.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148236 : Fin 149155) 1124443
    Elkies28.K28Z039.datum977.translatedRoot Elkies28.K28Z039.datum978.translatedRoot Elkies28.K28Z039.datum979.translatedRoot
    Elkies28.K28Z039.datum977.exponent Elkies28.K28Z039.datum978.exponent Elkies28.K28Z039.datum979.exponent
    Elkies28.K28Z039.datum977.root Elkies28.K28Z039.datum978.root Elkies28.K28Z039.datum979.root
    87394 87395 87396
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum977 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum977 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum977 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum977 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum977 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87394, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum978 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum978 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum978 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum978 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum978 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87395, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum979 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum979 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum979 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum979 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum979 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87396, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148236) =
      [(87394, 2), (87395, 2), (87396, 2)])

/-- Fully split scalar CSR row 148237, above 1124449. -/
theorem row_148237 : ordinaryPi (FullData.A.row (148237 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1124449) := ⟨Elkies28.K28Z039.datum980.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148237 : Fin 149155) 1124449
    Elkies28.K28Z039.datum980.translatedRoot Elkies28.K28Z039.datum981.translatedRoot Elkies28.K28Z039.datum982.translatedRoot
    Elkies28.K28Z039.datum980.exponent Elkies28.K28Z039.datum981.exponent Elkies28.K28Z039.datum982.exponent
    Elkies28.K28Z039.datum980.root Elkies28.K28Z039.datum981.root Elkies28.K28Z039.datum982.root
    87397 87398 87399
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum980 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum980 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum980 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum980 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum980 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87397, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum981 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum981 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum981 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum981 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum981 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87398, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum982 ∈ Elkies28.K28C436.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum982 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum982 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum982 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum982 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87399, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148237) =
      [(87397, 2), (87398, 2), (87399, 2)])

/-- Fully split scalar CSR row 148238, above 1124509. -/
theorem row_148238 : ordinaryPi (FullData.A.row (148238 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1124509) := ⟨Elkies28.K28Z039.datum983.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148238 : Fin 149155) 1124509
    Elkies28.K28Z039.datum983.translatedRoot Elkies28.K28Z039.datum984.translatedRoot Elkies28.K28Z039.datum985.translatedRoot
    Elkies28.K28Z039.datum983.exponent Elkies28.K28Z039.datum984.exponent Elkies28.K28Z039.datum985.exponent
    Elkies28.K28Z039.datum983.root Elkies28.K28Z039.datum984.root Elkies28.K28Z039.datum985.root
    87400 87401 87402
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum983 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum983 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum983 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum983 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum983 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87400, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum984 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum984 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum984 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum984 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum984 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87401, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum985 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum985 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum985 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum985 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum985 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87402, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148238) =
      [(87400, 2), (87401, 2), (87402, 2)])

/-- Fully split scalar CSR row 148239, above 1124551. -/
theorem row_148239 : ordinaryPi (FullData.A.row (148239 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1124551) := ⟨Elkies28.K28Z039.datum986.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148239 : Fin 149155) 1124551
    Elkies28.K28Z039.datum986.translatedRoot Elkies28.K28Z039.datum987.translatedRoot Elkies28.K28Z039.datum988.translatedRoot
    Elkies28.K28Z039.datum986.exponent Elkies28.K28Z039.datum987.exponent Elkies28.K28Z039.datum988.exponent
    Elkies28.K28Z039.datum986.root Elkies28.K28Z039.datum987.root Elkies28.K28Z039.datum988.root
    87403 87404 87405
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum986 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum986 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum986 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum986 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum986 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87403, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum987 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum987 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum987 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum987 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum987 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87404, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum988 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum988 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum988 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum988 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum988 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87405, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148239) =
      [(87403, 2), (87404, 2), (87405, 2)])

/-- Fully split scalar CSR row 148240, above 1124597. -/
theorem row_148240 : ordinaryPi (FullData.A.row (148240 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1124597) := ⟨Elkies28.K28Z039.datum991.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148240 : Fin 149155) 1124597
    Elkies28.K28Z039.datum991.translatedRoot Elkies28.K28Z039.datum992.translatedRoot Elkies28.K28Z039.datum993.translatedRoot
    Elkies28.K28Z039.datum991.exponent Elkies28.K28Z039.datum992.exponent Elkies28.K28Z039.datum993.exponent
    Elkies28.K28Z039.datum991.root Elkies28.K28Z039.datum992.root Elkies28.K28Z039.datum993.root
    87408 87409 87410
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum991 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum991 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum991 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum991 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum991 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87408, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum992 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum992 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum992 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum992 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum992 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87409, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum993 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum993 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum993 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum993 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum993 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87410, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148240) =
      [(87408, 2), (87409, 2), (87410, 2)])

/-- Fully split scalar CSR row 148241, above 1124603. -/
theorem row_148241 : ordinaryPi (FullData.A.row (148241 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1124603) := ⟨Elkies28.K28Z039.datum994.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148241 : Fin 149155) 1124603
    Elkies28.K28Z039.datum994.translatedRoot Elkies28.K28Z039.datum995.translatedRoot Elkies28.K28Z039.datum996.translatedRoot
    Elkies28.K28Z039.datum994.exponent Elkies28.K28Z039.datum995.exponent Elkies28.K28Z039.datum996.exponent
    Elkies28.K28Z039.datum994.root Elkies28.K28Z039.datum995.root Elkies28.K28Z039.datum996.root
    87411 87412 87413
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum994 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum994 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum994 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum994 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum994 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87411, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum995 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum995 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum995 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum995 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum995 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87412, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum996 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum996 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum996 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum996 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum996 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87413, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148241) =
      [(87411, 2), (87412, 2), (87413, 2)])

/-- Fully split scalar CSR row 148242, above 1124639. -/
theorem row_148242 : ordinaryPi (FullData.A.row (148242 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1124639) := ⟨Elkies28.K28Z039.datum997.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148242 : Fin 149155) 1124639
    Elkies28.K28Z039.datum997.translatedRoot Elkies28.K28Z039.datum998.translatedRoot Elkies28.K28Z039.datum999.translatedRoot
    Elkies28.K28Z039.datum997.exponent Elkies28.K28Z039.datum998.exponent Elkies28.K28Z039.datum999.exponent
    Elkies28.K28Z039.datum997.root Elkies28.K28Z039.datum998.root Elkies28.K28Z039.datum999.root
    87414 87415 87416
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum997 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum997 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum997 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum997 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum997 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87414, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum998 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum998 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum998 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum998 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum998 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87415, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum999 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum999 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum999 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum999 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum999 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87416, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148242) =
      [(87414, 2), (87415, 2), (87416, 2)])

/-- Fully split scalar CSR row 148243, above 1124659. -/
theorem row_148243 : ordinaryPi (FullData.A.row (148243 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1124659) := ⟨Elkies28.K28Z040.datum001.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148243 : Fin 149155) 1124659
    Elkies28.K28Z040.datum001.translatedRoot Elkies28.K28Z040.datum002.translatedRoot Elkies28.K28Z040.datum003.translatedRoot
    Elkies28.K28Z040.datum001.exponent Elkies28.K28Z040.datum002.exponent Elkies28.K28Z040.datum003.exponent
    Elkies28.K28Z040.datum001.root Elkies28.K28Z040.datum002.root Elkies28.K28Z040.datum003.root
    87418 87419 87420
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum001 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum001 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum001 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87418, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum002 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum002 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum002 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87419, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum003 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum003 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum003 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87420, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148243) =
      [(87418, 2), (87419, 2), (87420, 2)])

/-- Fully split scalar CSR row 148244, above 1124719. -/
theorem row_148244 : ordinaryPi (FullData.A.row (148244 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1124719) := ⟨Elkies28.K28Z040.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148244 : Fin 149155) 1124719
    Elkies28.K28Z040.datum007.translatedRoot Elkies28.K28Z040.datum008.translatedRoot Elkies28.K28Z040.datum009.translatedRoot
    Elkies28.K28Z040.datum007.exponent Elkies28.K28Z040.datum008.exponent Elkies28.K28Z040.datum009.exponent
    Elkies28.K28Z040.datum007.root Elkies28.K28Z040.datum008.root Elkies28.K28Z040.datum009.root
    87424 87425 87426
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum007 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum007 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum007 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87424, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum008 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum008 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum008 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87425, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum009 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum009 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum009 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87426, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148244) =
      [(87424, 2), (87425, 2), (87426, 2)])

/-- Fully split scalar CSR row 148245, above 1124987. -/
theorem row_148245 : ordinaryPi (FullData.A.row (148245 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1124987) := ⟨Elkies28.K28Z040.datum025.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148245 : Fin 149155) 1124987
    Elkies28.K28Z040.datum025.translatedRoot Elkies28.K28Z040.datum026.translatedRoot Elkies28.K28Z040.datum027.translatedRoot
    Elkies28.K28Z040.datum025.exponent Elkies28.K28Z040.datum026.exponent Elkies28.K28Z040.datum027.exponent
    Elkies28.K28Z040.datum025.root Elkies28.K28Z040.datum026.root Elkies28.K28Z040.datum027.root
    87442 87443 87444
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum025 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum025 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum025 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87442, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum026 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum026 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum026 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87443, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum027 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum027 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum027 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87444, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148245) =
      [(87442, 2), (87443, 2), (87444, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
