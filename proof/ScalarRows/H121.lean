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
/-- Fully split scalar CSR row 145746, above 917159. -/
theorem row_145746 : ordinaryPi (FullData.A.row (145746 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 917159) := ⟨Elkies28.K28Z025.datum025.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145746 : Fin 149155) 917159
    Elkies28.K28Z025.datum025.translatedRoot Elkies28.K28Z025.datum026.translatedRoot Elkies28.K28Z025.datum027.translatedRoot
    Elkies28.K28Z025.datum025.exponent Elkies28.K28Z025.datum026.exponent Elkies28.K28Z025.datum027.exponent
    Elkies28.K28Z025.datum025.root Elkies28.K28Z025.datum026.root Elkies28.K28Z025.datum027.root
    72442 72443 72444
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum025 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum025 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum025 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72442, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum026 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum026 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum026 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72443, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum027 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum027 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum027 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72444, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145746) =
      [(72442, 2), (72443, 2), (72444, 2)])

/-- Fully split scalar CSR row 145747, above 917239. -/
theorem row_145747 : ordinaryPi (FullData.A.row (145747 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 917239) := ⟨Elkies28.K28Z025.datum029.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145747 : Fin 149155) 917239
    Elkies28.K28Z025.datum029.translatedRoot Elkies28.K28Z025.datum030.translatedRoot Elkies28.K28Z025.datum031.translatedRoot
    Elkies28.K28Z025.datum029.exponent Elkies28.K28Z025.datum030.exponent Elkies28.K28Z025.datum031.exponent
    Elkies28.K28Z025.datum029.root Elkies28.K28Z025.datum030.root Elkies28.K28Z025.datum031.root
    72446 72447 72448
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum029 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum029 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum029 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72446, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum030 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum030 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum030 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72447, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum031 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum031 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum031 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72448, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145747) =
      [(72446, 2), (72447, 2), (72448, 2)])

/-- Fully split scalar CSR row 145748, above 917251. -/
theorem row_145748 : ordinaryPi (FullData.A.row (145748 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 917251) := ⟨Elkies28.K28Z025.datum032.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145748 : Fin 149155) 917251
    Elkies28.K28Z025.datum032.translatedRoot Elkies28.K28Z025.datum033.translatedRoot Elkies28.K28Z025.datum034.translatedRoot
    Elkies28.K28Z025.datum032.exponent Elkies28.K28Z025.datum033.exponent Elkies28.K28Z025.datum034.exponent
    Elkies28.K28Z025.datum032.root Elkies28.K28Z025.datum033.root Elkies28.K28Z025.datum034.root
    72449 72450 72451
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum032 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum032 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum032 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72449, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum033 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum033 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum033 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72450, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum034 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum034 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum034 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72451, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145748) =
      [(72449, 2), (72450, 2), (72451, 2)])

/-- Fully split scalar CSR row 145749, above 917407. -/
theorem row_145749 : ordinaryPi (FullData.A.row (145749 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 917407) := ⟨Elkies28.K28Z025.datum039.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145749 : Fin 149155) 917407
    Elkies28.K28Z025.datum039.translatedRoot Elkies28.K28Z025.datum040.translatedRoot Elkies28.K28Z025.datum041.translatedRoot
    Elkies28.K28Z025.datum039.exponent Elkies28.K28Z025.datum040.exponent Elkies28.K28Z025.datum041.exponent
    Elkies28.K28Z025.datum039.root Elkies28.K28Z025.datum040.root Elkies28.K28Z025.datum041.root
    72456 72457 72458
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum039 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum039 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum039 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72456, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum040 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum040 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum040 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72457, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum041 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum041 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum041 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72458, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145749) =
      [(72456, 2), (72457, 2), (72458, 2)])

/-- Fully split scalar CSR row 145750, above 917471. -/
theorem row_145750 : ordinaryPi (FullData.A.row (145750 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 917471) := ⟨Elkies28.K28Z025.datum044.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145750 : Fin 149155) 917471
    Elkies28.K28Z025.datum044.translatedRoot Elkies28.K28Z025.datum045.translatedRoot Elkies28.K28Z025.datum046.translatedRoot
    Elkies28.K28Z025.datum044.exponent Elkies28.K28Z025.datum045.exponent Elkies28.K28Z025.datum046.exponent
    Elkies28.K28Z025.datum044.root Elkies28.K28Z025.datum045.root Elkies28.K28Z025.datum046.root
    72461 72462 72463
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum044 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum044 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum044 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72461, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum045 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum045 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum045 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72462, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum046 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum046 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum046 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72463, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145750) =
      [(72461, 2), (72462, 2), (72463, 2)])

/-- Fully split scalar CSR row 145751, above 917519. -/
theorem row_145751 : ordinaryPi (FullData.A.row (145751 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 917519) := ⟨Elkies28.K28Z025.datum048.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145751 : Fin 149155) 917519
    Elkies28.K28Z025.datum048.translatedRoot Elkies28.K28Z025.datum049.translatedRoot Elkies28.K28Z025.datum050.translatedRoot
    Elkies28.K28Z025.datum048.exponent Elkies28.K28Z025.datum049.exponent Elkies28.K28Z025.datum050.exponent
    Elkies28.K28Z025.datum048.root Elkies28.K28Z025.datum049.root Elkies28.K28Z025.datum050.root
    72465 72466 72467
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum048 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum048 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum048 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72465, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum049 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum049 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum049 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72466, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum050 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum050 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum050 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72467, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145751) =
      [(72465, 2), (72466, 2), (72467, 2)])

/-- Fully split scalar CSR row 145752, above 917549. -/
theorem row_145752 : ordinaryPi (FullData.A.row (145752 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 917549) := ⟨Elkies28.K28Z025.datum051.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145752 : Fin 149155) 917549
    Elkies28.K28Z025.datum051.translatedRoot Elkies28.K28Z025.datum052.translatedRoot Elkies28.K28Z025.datum053.translatedRoot
    Elkies28.K28Z025.datum051.exponent Elkies28.K28Z025.datum052.exponent Elkies28.K28Z025.datum053.exponent
    Elkies28.K28Z025.datum051.root Elkies28.K28Z025.datum052.root Elkies28.K28Z025.datum053.root
    72468 72469 72470
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum051 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum051 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum051 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72468, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum052 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum052 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum052 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72469, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum053 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum053 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum053 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72470, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145752) =
      [(72468, 2), (72469, 2), (72470, 2)])

/-- Fully split scalar CSR row 145753, above 917659. -/
theorem row_145753 : ordinaryPi (FullData.A.row (145753 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 917659) := ⟨Elkies28.K28Z025.datum057.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145753 : Fin 149155) 917659
    Elkies28.K28Z025.datum057.translatedRoot Elkies28.K28Z025.datum058.translatedRoot Elkies28.K28Z025.datum059.translatedRoot
    Elkies28.K28Z025.datum057.exponent Elkies28.K28Z025.datum058.exponent Elkies28.K28Z025.datum059.exponent
    Elkies28.K28Z025.datum057.root Elkies28.K28Z025.datum058.root Elkies28.K28Z025.datum059.root
    72474 72475 72476
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum057 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum057 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum057 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72474, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum058 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum058 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum058 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72475, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum059 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum059 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum059 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72476, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145753) =
      [(72474, 2), (72475, 2), (72476, 2)])

/-- Fully split scalar CSR row 145754, above 917669. -/
theorem row_145754 : ordinaryPi (FullData.A.row (145754 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 917669) := ⟨Elkies28.K28Z025.datum060.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145754 : Fin 149155) 917669
    Elkies28.K28Z025.datum060.translatedRoot Elkies28.K28Z025.datum061.translatedRoot Elkies28.K28Z025.datum062.translatedRoot
    Elkies28.K28Z025.datum060.exponent Elkies28.K28Z025.datum061.exponent Elkies28.K28Z025.datum062.exponent
    Elkies28.K28Z025.datum060.root Elkies28.K28Z025.datum061.root Elkies28.K28Z025.datum062.root
    72477 72478 72479
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum060 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum060 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum060 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72477, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum061 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum061 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum061 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72478, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum062 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum062 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum062 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72479, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145754) =
      [(72477, 2), (72478, 2), (72479, 2)])

/-- Fully split scalar CSR row 145755, above 917767. -/
theorem row_145755 : ordinaryPi (FullData.A.row (145755 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 917767) := ⟨Elkies28.K28Z025.datum069.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145755 : Fin 149155) 917767
    Elkies28.K28Z025.datum069.translatedRoot Elkies28.K28Z025.datum070.translatedRoot Elkies28.K28Z025.datum071.translatedRoot
    Elkies28.K28Z025.datum069.exponent Elkies28.K28Z025.datum070.exponent Elkies28.K28Z025.datum071.exponent
    Elkies28.K28Z025.datum069.root Elkies28.K28Z025.datum070.root Elkies28.K28Z025.datum071.root
    72486 72487 72488
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum069 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum069 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum069 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72486, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum070 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum070 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum070 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72487, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum071 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum071 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum071 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72488, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145755) =
      [(72486, 2), (72487, 2), (72488, 2)])

/-- Fully split scalar CSR row 145756, above 917783. -/
theorem row_145756 : ordinaryPi (FullData.A.row (145756 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 917783) := ⟨Elkies28.K28Z025.datum074.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145756 : Fin 149155) 917783
    Elkies28.K28Z025.datum074.translatedRoot Elkies28.K28Z025.datum075.translatedRoot Elkies28.K28Z025.datum076.translatedRoot
    Elkies28.K28Z025.datum074.exponent Elkies28.K28Z025.datum075.exponent Elkies28.K28Z025.datum076.exponent
    Elkies28.K28Z025.datum074.root Elkies28.K28Z025.datum075.root Elkies28.K28Z025.datum076.root
    72491 72492 72493
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum074 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum074 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum074 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72491, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum075 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum075 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum075 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72492, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum076 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum076 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum076 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72493, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145756) =
      [(72491, 2), (72492, 2), (72493, 2)])

/-- Fully split scalar CSR row 145757, above 917809. -/
theorem row_145757 : ordinaryPi (FullData.A.row (145757 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 917809) := ⟨Elkies28.K28Z025.datum078.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145757 : Fin 149155) 917809
    Elkies28.K28Z025.datum078.translatedRoot Elkies28.K28Z025.datum079.translatedRoot Elkies28.K28Z025.datum080.translatedRoot
    Elkies28.K28Z025.datum078.exponent Elkies28.K28Z025.datum079.exponent Elkies28.K28Z025.datum080.exponent
    Elkies28.K28Z025.datum078.root Elkies28.K28Z025.datum079.root Elkies28.K28Z025.datum080.root
    72495 72496 72497
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum078 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum078 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum078 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72495, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum079 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum079 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum079 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72496, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum080 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum080 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum080 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72497, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145757) =
      [(72495, 2), (72496, 2), (72497, 2)])

/-- Fully split scalar CSR row 145758, above 918161. -/
theorem row_145758 : ordinaryPi (FullData.A.row (145758 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 918161) := ⟨Elkies28.K28Z025.datum098.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145758 : Fin 149155) 918161
    Elkies28.K28Z025.datum098.translatedRoot Elkies28.K28Z025.datum099.translatedRoot Elkies28.K28Z025.datum100.translatedRoot
    Elkies28.K28Z025.datum098.exponent Elkies28.K28Z025.datum099.exponent Elkies28.K28Z025.datum100.exponent
    Elkies28.K28Z025.datum098.root Elkies28.K28Z025.datum099.root Elkies28.K28Z025.datum100.root
    72515 72516 72517
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum098 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum098 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum098 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72515, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum099 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum099 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum099 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72516, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum100 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum100 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum100 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72517, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145758) =
      [(72515, 2), (72516, 2), (72517, 2)])

/-- Fully split scalar CSR row 145759, above 918257. -/
theorem row_145759 : ordinaryPi (FullData.A.row (145759 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 918257) := ⟨Elkies28.K28Z025.datum104.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145759 : Fin 149155) 918257
    Elkies28.K28Z025.datum104.translatedRoot Elkies28.K28Z025.datum105.translatedRoot Elkies28.K28Z025.datum106.translatedRoot
    Elkies28.K28Z025.datum104.exponent Elkies28.K28Z025.datum105.exponent Elkies28.K28Z025.datum106.exponent
    Elkies28.K28Z025.datum104.root Elkies28.K28Z025.datum105.root Elkies28.K28Z025.datum106.root
    72521 72522 72523
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum104 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum104 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum104 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72521, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum105 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum105 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum105 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72522, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum106 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum106 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum106 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72523, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145759) =
      [(72521, 2), (72522, 2), (72523, 2)])

/-- Fully split scalar CSR row 145760, above 918263. -/
theorem row_145760 : ordinaryPi (FullData.A.row (145760 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 918263) := ⟨Elkies28.K28Z025.datum107.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145760 : Fin 149155) 918263
    Elkies28.K28Z025.datum107.translatedRoot Elkies28.K28Z025.datum108.translatedRoot Elkies28.K28Z025.datum109.translatedRoot
    Elkies28.K28Z025.datum107.exponent Elkies28.K28Z025.datum108.exponent Elkies28.K28Z025.datum109.exponent
    Elkies28.K28Z025.datum107.root Elkies28.K28Z025.datum108.root Elkies28.K28Z025.datum109.root
    72524 72525 72526
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum107 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum107 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum107 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72524, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum108 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum108 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum108 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72525, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum109 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum109 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum109 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72526, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145760) =
      [(72524, 2), (72525, 2), (72526, 2)])

/-- Fully split scalar CSR row 145761, above 918319. -/
theorem row_145761 : ordinaryPi (FullData.A.row (145761 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 918319) := ⟨Elkies28.K28Z025.datum111.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145761 : Fin 149155) 918319
    Elkies28.K28Z025.datum111.translatedRoot Elkies28.K28Z025.datum112.translatedRoot Elkies28.K28Z025.datum113.translatedRoot
    Elkies28.K28Z025.datum111.exponent Elkies28.K28Z025.datum112.exponent Elkies28.K28Z025.datum113.exponent
    Elkies28.K28Z025.datum111.root Elkies28.K28Z025.datum112.root Elkies28.K28Z025.datum113.root
    72528 72529 72530
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum111 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum111 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum111 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72528, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum112 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum112 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum112 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72529, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum113 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum113 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum113 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72530, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145761) =
      [(72528, 2), (72529, 2), (72530, 2)])

/-- Fully split scalar CSR row 145762, above 918361. -/
theorem row_145762 : ordinaryPi (FullData.A.row (145762 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 918361) := ⟨Elkies28.K28Z025.datum116.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145762 : Fin 149155) 918361
    Elkies28.K28Z025.datum116.translatedRoot Elkies28.K28Z025.datum117.translatedRoot Elkies28.K28Z025.datum118.translatedRoot
    Elkies28.K28Z025.datum116.exponent Elkies28.K28Z025.datum117.exponent Elkies28.K28Z025.datum118.exponent
    Elkies28.K28Z025.datum116.root Elkies28.K28Z025.datum117.root Elkies28.K28Z025.datum118.root
    72533 72534 72535
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum116 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum116 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum116 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72533, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum117 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum117 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum117 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72534, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum118 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum118 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum118 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72535, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145762) =
      [(72533, 2), (72534, 2), (72535, 2)])

/-- Fully split scalar CSR row 145763, above 918371. -/
theorem row_145763 : ordinaryPi (FullData.A.row (145763 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 918371) := ⟨Elkies28.K28Z025.datum119.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145763 : Fin 149155) 918371
    Elkies28.K28Z025.datum119.translatedRoot Elkies28.K28Z025.datum120.translatedRoot Elkies28.K28Z025.datum121.translatedRoot
    Elkies28.K28Z025.datum119.exponent Elkies28.K28Z025.datum120.exponent Elkies28.K28Z025.datum121.exponent
    Elkies28.K28Z025.datum119.root Elkies28.K28Z025.datum120.root Elkies28.K28Z025.datum121.root
    72536 72537 72538
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum119 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum119 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum119 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72536, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum120 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum120 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum120 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72537, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum121 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum121 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum121 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72538, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145763) =
      [(72536, 2), (72537, 2), (72538, 2)])

/-- Fully split scalar CSR row 145764, above 918389. -/
theorem row_145764 : ordinaryPi (FullData.A.row (145764 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 918389) := ⟨Elkies28.K28Z025.datum122.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145764 : Fin 149155) 918389
    Elkies28.K28Z025.datum122.translatedRoot Elkies28.K28Z025.datum123.translatedRoot Elkies28.K28Z025.datum124.translatedRoot
    Elkies28.K28Z025.datum122.exponent Elkies28.K28Z025.datum123.exponent Elkies28.K28Z025.datum124.exponent
    Elkies28.K28Z025.datum122.root Elkies28.K28Z025.datum123.root Elkies28.K28Z025.datum124.root
    72539 72540 72541
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum122 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum122 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum122 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72539, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum123 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum123 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum123 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72540, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum124 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum124 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum124 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72541, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145764) =
      [(72539, 2), (72540, 2), (72541, 2)])

/-- Fully split scalar CSR row 145765, above 918433. -/
theorem row_145765 : ordinaryPi (FullData.A.row (145765 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 918433) := ⟨Elkies28.K28Z025.datum125.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145765 : Fin 149155) 918433
    Elkies28.K28Z025.datum125.translatedRoot Elkies28.K28Z025.datum126.translatedRoot Elkies28.K28Z025.datum127.translatedRoot
    Elkies28.K28Z025.datum125.exponent Elkies28.K28Z025.datum126.exponent Elkies28.K28Z025.datum127.exponent
    Elkies28.K28Z025.datum125.root Elkies28.K28Z025.datum126.root Elkies28.K28Z025.datum127.root
    72542 72543 72544
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum125 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum125 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum125 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72542, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum126 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum126 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum126 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72543, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum127 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum127 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum127 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72544, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145765) =
      [(72542, 2), (72543, 2), (72544, 2)])

/-- Fully split scalar CSR row 145766, above 918469. -/
theorem row_145766 : ordinaryPi (FullData.A.row (145766 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 918469) := ⟨Elkies28.K28Z025.datum129.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145766 : Fin 149155) 918469
    Elkies28.K28Z025.datum129.translatedRoot Elkies28.K28Z025.datum130.translatedRoot Elkies28.K28Z025.datum131.translatedRoot
    Elkies28.K28Z025.datum129.exponent Elkies28.K28Z025.datum130.exponent Elkies28.K28Z025.datum131.exponent
    Elkies28.K28Z025.datum129.root Elkies28.K28Z025.datum130.root Elkies28.K28Z025.datum131.root
    72546 72547 72548
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum129 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum129 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum129 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72546, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum130 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum130 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum130 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72547, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum131 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum131 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum131 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72548, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145766) =
      [(72546, 2), (72547, 2), (72548, 2)])

/-- Fully split scalar CSR row 145767, above 918539. -/
theorem row_145767 : ordinaryPi (FullData.A.row (145767 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 918539) := ⟨Elkies28.K28Z025.datum133.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145767 : Fin 149155) 918539
    Elkies28.K28Z025.datum133.translatedRoot Elkies28.K28Z025.datum134.translatedRoot Elkies28.K28Z025.datum135.translatedRoot
    Elkies28.K28Z025.datum133.exponent Elkies28.K28Z025.datum134.exponent Elkies28.K28Z025.datum135.exponent
    Elkies28.K28Z025.datum133.root Elkies28.K28Z025.datum134.root Elkies28.K28Z025.datum135.root
    72550 72551 72552
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum133 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum133 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum133 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72550, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum134 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum134 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum134 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72551, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum135 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum135 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum135 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72552, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145767) =
      [(72550, 2), (72551, 2), (72552, 2)])

/-- Fully split scalar CSR row 145768, above 918581. -/
theorem row_145768 : ordinaryPi (FullData.A.row (145768 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 918581) := ⟨Elkies28.K28Z025.datum136.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145768 : Fin 149155) 918581
    Elkies28.K28Z025.datum136.translatedRoot Elkies28.K28Z025.datum137.translatedRoot Elkies28.K28Z025.datum138.translatedRoot
    Elkies28.K28Z025.datum136.exponent Elkies28.K28Z025.datum137.exponent Elkies28.K28Z025.datum138.exponent
    Elkies28.K28Z025.datum136.root Elkies28.K28Z025.datum137.root Elkies28.K28Z025.datum138.root
    72553 72554 72555
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum136 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum136 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum136 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72553, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum137 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum137 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum137 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72554, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum138 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum138 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum138 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72555, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145768) =
      [(72553, 2), (72554, 2), (72555, 2)])

/-- Fully split scalar CSR row 145769, above 918647. -/
theorem row_145769 : ordinaryPi (FullData.A.row (145769 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 918647) := ⟨Elkies28.K28Z025.datum141.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145769 : Fin 149155) 918647
    Elkies28.K28Z025.datum141.translatedRoot Elkies28.K28Z025.datum142.translatedRoot Elkies28.K28Z025.datum143.translatedRoot
    Elkies28.K28Z025.datum141.exponent Elkies28.K28Z025.datum142.exponent Elkies28.K28Z025.datum143.exponent
    Elkies28.K28Z025.datum141.root Elkies28.K28Z025.datum142.root Elkies28.K28Z025.datum143.root
    72558 72559 72560
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum141 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum141 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum141 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72558, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum142 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum142 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum142 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72559, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum143 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum143 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum143 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72560, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145769) =
      [(72558, 2), (72559, 2), (72560, 2)])

/-- Fully split scalar CSR row 145770, above 918763. -/
theorem row_145770 : ordinaryPi (FullData.A.row (145770 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 918763) := ⟨Elkies28.K28Z025.datum148.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145770 : Fin 149155) 918763
    Elkies28.K28Z025.datum148.translatedRoot Elkies28.K28Z025.datum149.translatedRoot Elkies28.K28Z025.datum150.translatedRoot
    Elkies28.K28Z025.datum148.exponent Elkies28.K28Z025.datum149.exponent Elkies28.K28Z025.datum150.exponent
    Elkies28.K28Z025.datum148.root Elkies28.K28Z025.datum149.root Elkies28.K28Z025.datum150.root
    72565 72566 72567
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum148 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum148 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum148 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72565, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum149 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum149 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum149 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72566, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum150 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum150 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum150 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72567, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145770) =
      [(72565, 2), (72566, 2), (72567, 2)])

/-- Fully split scalar CSR row 145771, above 918899. -/
theorem row_145771 : ordinaryPi (FullData.A.row (145771 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 918899) := ⟨Elkies28.K28Z025.datum158.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145771 : Fin 149155) 918899
    Elkies28.K28Z025.datum158.translatedRoot Elkies28.K28Z025.datum159.translatedRoot Elkies28.K28Z025.datum160.translatedRoot
    Elkies28.K28Z025.datum158.exponent Elkies28.K28Z025.datum159.exponent Elkies28.K28Z025.datum160.exponent
    Elkies28.K28Z025.datum158.root Elkies28.K28Z025.datum159.root Elkies28.K28Z025.datum160.root
    72575 72576 72577
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum158 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum158 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum158 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72575, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum159 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum159 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum159 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72576, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum160 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum160 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum160 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72577, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145771) =
      [(72575, 2), (72576, 2), (72577, 2)])

/-- Fully split scalar CSR row 145772, above 918943. -/
theorem row_145772 : ordinaryPi (FullData.A.row (145772 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 918943) := ⟨Elkies28.K28Z025.datum162.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145772 : Fin 149155) 918943
    Elkies28.K28Z025.datum162.translatedRoot Elkies28.K28Z025.datum163.translatedRoot Elkies28.K28Z025.datum164.translatedRoot
    Elkies28.K28Z025.datum162.exponent Elkies28.K28Z025.datum163.exponent Elkies28.K28Z025.datum164.exponent
    Elkies28.K28Z025.datum162.root Elkies28.K28Z025.datum163.root Elkies28.K28Z025.datum164.root
    72579 72580 72581
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum162 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum162 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum162 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72579, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum163 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum163 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum163 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72580, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum164 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum164 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum164 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72581, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145772) =
      [(72579, 2), (72580, 2), (72581, 2)])

/-- Fully split scalar CSR row 145773, above 918959. -/
theorem row_145773 : ordinaryPi (FullData.A.row (145773 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 918959) := ⟨Elkies28.K28Z025.datum167.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145773 : Fin 149155) 918959
    Elkies28.K28Z025.datum167.translatedRoot Elkies28.K28Z025.datum168.translatedRoot Elkies28.K28Z025.datum169.translatedRoot
    Elkies28.K28Z025.datum167.exponent Elkies28.K28Z025.datum168.exponent Elkies28.K28Z025.datum169.exponent
    Elkies28.K28Z025.datum167.root Elkies28.K28Z025.datum168.root Elkies28.K28Z025.datum169.root
    72584 72585 72586
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum167 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum167 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum167 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72584, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum168 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum168 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum168 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72585, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum169 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum169 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum169 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72586, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145773) =
      [(72584, 2), (72585, 2), (72586, 2)])

/-- Fully split scalar CSR row 145774, above 919021. -/
theorem row_145774 : ordinaryPi (FullData.A.row (145774 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 919021) := ⟨Elkies28.K28Z025.datum172.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145774 : Fin 149155) 919021
    Elkies28.K28Z025.datum172.translatedRoot Elkies28.K28Z025.datum173.translatedRoot Elkies28.K28Z025.datum174.translatedRoot
    Elkies28.K28Z025.datum172.exponent Elkies28.K28Z025.datum173.exponent Elkies28.K28Z025.datum174.exponent
    Elkies28.K28Z025.datum172.root Elkies28.K28Z025.datum173.root Elkies28.K28Z025.datum174.root
    72589 72590 72591
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum172 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum172 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum172 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72589, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum173 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum173 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum173 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72590, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum174 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum174 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum174 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72591, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145774) =
      [(72589, 2), (72590, 2), (72591, 2)])

/-- Fully split scalar CSR row 145775, above 919033. -/
theorem row_145775 : ordinaryPi (FullData.A.row (145775 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 919033) := ⟨Elkies28.K28Z025.datum176.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145775 : Fin 149155) 919033
    Elkies28.K28Z025.datum176.translatedRoot Elkies28.K28Z025.datum177.translatedRoot Elkies28.K28Z025.datum178.translatedRoot
    Elkies28.K28Z025.datum176.exponent Elkies28.K28Z025.datum177.exponent Elkies28.K28Z025.datum178.exponent
    Elkies28.K28Z025.datum176.root Elkies28.K28Z025.datum177.root Elkies28.K28Z025.datum178.root
    72593 72594 72595
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum176 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum176 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum176 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72593, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum177 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum177 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum177 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72594, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum178 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum178 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum178 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72595, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145775) =
      [(72593, 2), (72594, 2), (72595, 2)])

/-- Fully split scalar CSR row 145776, above 919153. -/
theorem row_145776 : ordinaryPi (FullData.A.row (145776 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 919153) := ⟨Elkies28.K28Z025.datum184.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145776 : Fin 149155) 919153
    Elkies28.K28Z025.datum184.translatedRoot Elkies28.K28Z025.datum185.translatedRoot Elkies28.K28Z025.datum186.translatedRoot
    Elkies28.K28Z025.datum184.exponent Elkies28.K28Z025.datum185.exponent Elkies28.K28Z025.datum186.exponent
    Elkies28.K28Z025.datum184.root Elkies28.K28Z025.datum185.root Elkies28.K28Z025.datum186.root
    72601 72602 72603
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum184 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum184 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum184 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72601, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum185 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum185 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum185 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72602, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum186 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum186 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum186 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72603, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145776) =
      [(72601, 2), (72602, 2), (72603, 2)])

/-- Fully split scalar CSR row 145777, above 919169. -/
theorem row_145777 : ordinaryPi (FullData.A.row (145777 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 919169) := ⟨Elkies28.K28Z025.datum187.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145777 : Fin 149155) 919169
    Elkies28.K28Z025.datum187.translatedRoot Elkies28.K28Z025.datum188.translatedRoot Elkies28.K28Z025.datum189.translatedRoot
    Elkies28.K28Z025.datum187.exponent Elkies28.K28Z025.datum188.exponent Elkies28.K28Z025.datum189.exponent
    Elkies28.K28Z025.datum187.root Elkies28.K28Z025.datum188.root Elkies28.K28Z025.datum189.root
    72604 72605 72606
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum187 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum187 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum187 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72604, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum188 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum188 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum188 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum189 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum189 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum189 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72606, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145777) =
      [(72604, 2), (72605, 2), (72606, 2)])

/-- Fully split scalar CSR row 145778, above 919229. -/
theorem row_145778 : ordinaryPi (FullData.A.row (145778 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 919229) := ⟨Elkies28.K28Z025.datum192.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145778 : Fin 149155) 919229
    Elkies28.K28Z025.datum192.translatedRoot Elkies28.K28Z025.datum193.translatedRoot Elkies28.K28Z025.datum194.translatedRoot
    Elkies28.K28Z025.datum192.exponent Elkies28.K28Z025.datum193.exponent Elkies28.K28Z025.datum194.exponent
    Elkies28.K28Z025.datum192.root Elkies28.K28Z025.datum193.root Elkies28.K28Z025.datum194.root
    72609 72610 72611
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum192 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum192 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum192 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72609, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum193 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum193 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum193 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72610, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum194 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum194 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum194 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72611, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145778) =
      [(72609, 2), (72610, 2), (72611, 2)])

/-- Fully split scalar CSR row 145779, above 919267. -/
theorem row_145779 : ordinaryPi (FullData.A.row (145779 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 919267) := ⟨Elkies28.K28Z025.datum196.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145779 : Fin 149155) 919267
    Elkies28.K28Z025.datum196.translatedRoot Elkies28.K28Z025.datum197.translatedRoot Elkies28.K28Z025.datum198.translatedRoot
    Elkies28.K28Z025.datum196.exponent Elkies28.K28Z025.datum197.exponent Elkies28.K28Z025.datum198.exponent
    Elkies28.K28Z025.datum196.root Elkies28.K28Z025.datum197.root Elkies28.K28Z025.datum198.root
    72613 72614 72615
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum196 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum196 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum196 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72613, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum197 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum197 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum197 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72614, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum198 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum198 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum198 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72615, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145779) =
      [(72613, 2), (72614, 2), (72615, 2)])

/-- Fully split scalar CSR row 145780, above 919393. -/
theorem row_145780 : ordinaryPi (FullData.A.row (145780 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 919393) := ⟨Elkies28.K28Z025.datum203.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145780 : Fin 149155) 919393
    Elkies28.K28Z025.datum203.translatedRoot Elkies28.K28Z025.datum204.translatedRoot Elkies28.K28Z025.datum205.translatedRoot
    Elkies28.K28Z025.datum203.exponent Elkies28.K28Z025.datum204.exponent Elkies28.K28Z025.datum205.exponent
    Elkies28.K28Z025.datum203.root Elkies28.K28Z025.datum204.root Elkies28.K28Z025.datum205.root
    72620 72621 72622
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum203 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum203 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum203 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72620, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum204 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum204 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum204 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72621, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum205 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum205 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum205 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72622, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145780) =
      [(72620, 2), (72621, 2), (72622, 2)])

/-- Fully split scalar CSR row 145781, above 919417. -/
theorem row_145781 : ordinaryPi (FullData.A.row (145781 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 919417) := ⟨Elkies28.K28Z025.datum206.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145781 : Fin 149155) 919417
    Elkies28.K28Z025.datum206.translatedRoot Elkies28.K28Z025.datum207.translatedRoot Elkies28.K28Z025.datum208.translatedRoot
    Elkies28.K28Z025.datum206.exponent Elkies28.K28Z025.datum207.exponent Elkies28.K28Z025.datum208.exponent
    Elkies28.K28Z025.datum206.root Elkies28.K28Z025.datum207.root Elkies28.K28Z025.datum208.root
    72623 72624 72625
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum206 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum206 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum206 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72623, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum207 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum207 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum207 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72624, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum208 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum208 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum208 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72625, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145781) =
      [(72623, 2), (72624, 2), (72625, 2)])

/-- Fully split scalar CSR row 145782, above 919769. -/
theorem row_145782 : ordinaryPi (FullData.A.row (145782 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 919769) := ⟨Elkies28.K28Z025.datum220.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145782 : Fin 149155) 919769
    Elkies28.K28Z025.datum220.translatedRoot Elkies28.K28Z025.datum221.translatedRoot Elkies28.K28Z025.datum222.translatedRoot
    Elkies28.K28Z025.datum220.exponent Elkies28.K28Z025.datum221.exponent Elkies28.K28Z025.datum222.exponent
    Elkies28.K28Z025.datum220.root Elkies28.K28Z025.datum221.root Elkies28.K28Z025.datum222.root
    72637 72638 72639
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum220 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum220 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum220 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72637, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum221 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum221 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum221 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72638, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum222 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum222 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum222 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72639, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145782) =
      [(72637, 2), (72638, 2), (72639, 2)])

/-- Fully split scalar CSR row 145783, above 919811. -/
theorem row_145783 : ordinaryPi (FullData.A.row (145783 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 919811) := ⟨Elkies28.K28Z025.datum225.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145783 : Fin 149155) 919811
    Elkies28.K28Z025.datum225.translatedRoot Elkies28.K28Z025.datum226.translatedRoot Elkies28.K28Z025.datum227.translatedRoot
    Elkies28.K28Z025.datum225.exponent Elkies28.K28Z025.datum226.exponent Elkies28.K28Z025.datum227.exponent
    Elkies28.K28Z025.datum225.root Elkies28.K28Z025.datum226.root Elkies28.K28Z025.datum227.root
    72642 72643 72644
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum225 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum225 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum225 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72642, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum226 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum226 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum226 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72643, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum227 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum227 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum227 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72644, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145783) =
      [(72642, 2), (72643, 2), (72644, 2)])

/-- Fully split scalar CSR row 145784, above 919939. -/
theorem row_145784 : ordinaryPi (FullData.A.row (145784 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 919939) := ⟨Elkies28.K28Z025.datum237.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145784 : Fin 149155) 919939
    Elkies28.K28Z025.datum237.translatedRoot Elkies28.K28Z025.datum238.translatedRoot Elkies28.K28Z025.datum239.translatedRoot
    Elkies28.K28Z025.datum237.exponent Elkies28.K28Z025.datum238.exponent Elkies28.K28Z025.datum239.exponent
    Elkies28.K28Z025.datum237.root Elkies28.K28Z025.datum238.root Elkies28.K28Z025.datum239.root
    72654 72655 72656
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum237 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum237 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum237 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72654, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum238 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum238 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum238 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72655, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum239 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum239 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum239 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72656, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145784) =
      [(72654, 2), (72655, 2), (72656, 2)])

/-- Fully split scalar CSR row 145785, above 919949. -/
theorem row_145785 : ordinaryPi (FullData.A.row (145785 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 919949) := ⟨Elkies28.K28Z025.datum240.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145785 : Fin 149155) 919949
    Elkies28.K28Z025.datum240.translatedRoot Elkies28.K28Z025.datum241.translatedRoot Elkies28.K28Z025.datum242.translatedRoot
    Elkies28.K28Z025.datum240.exponent Elkies28.K28Z025.datum241.exponent Elkies28.K28Z025.datum242.exponent
    Elkies28.K28Z025.datum240.root Elkies28.K28Z025.datum241.root Elkies28.K28Z025.datum242.root
    72657 72658 72659
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum240 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum240 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum240 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72657, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum241 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum241 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum241 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72658, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum242 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum242 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum242 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72659, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145785) =
      [(72657, 2), (72658, 2), (72659, 2)])

/-- Fully split scalar CSR row 145786, above 919951. -/
theorem row_145786 : ordinaryPi (FullData.A.row (145786 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 919951) := ⟨Elkies28.K28Z025.datum243.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145786 : Fin 149155) 919951
    Elkies28.K28Z025.datum243.translatedRoot Elkies28.K28Z025.datum244.translatedRoot Elkies28.K28Z025.datum245.translatedRoot
    Elkies28.K28Z025.datum243.exponent Elkies28.K28Z025.datum244.exponent Elkies28.K28Z025.datum245.exponent
    Elkies28.K28Z025.datum243.root Elkies28.K28Z025.datum244.root Elkies28.K28Z025.datum245.root
    72660 72661 72662
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum243 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum243 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum243 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72660, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum244 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum244 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum244 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72661, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum245 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum245 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum245 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72662, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145786) =
      [(72660, 2), (72661, 2), (72662, 2)])

/-- Fully split scalar CSR row 145787, above 920167. -/
theorem row_145787 : ordinaryPi (FullData.A.row (145787 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 920167) := ⟨Elkies28.K28Z025.datum251.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145787 : Fin 149155) 920167
    Elkies28.K28Z025.datum251.translatedRoot Elkies28.K28Z025.datum252.translatedRoot Elkies28.K28Z025.datum253.translatedRoot
    Elkies28.K28Z025.datum251.exponent Elkies28.K28Z025.datum252.exponent Elkies28.K28Z025.datum253.exponent
    Elkies28.K28Z025.datum251.root Elkies28.K28Z025.datum252.root Elkies28.K28Z025.datum253.root
    72668 72669 72670
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum251 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum251 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum251 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72668, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum252 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum252 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum252 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72669, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum253 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum253 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum253 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72670, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145787) =
      [(72668, 2), (72669, 2), (72670, 2)])

/-- Fully split scalar CSR row 145788, above 920219. -/
theorem row_145788 : ordinaryPi (FullData.A.row (145788 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 920219) := ⟨Elkies28.K28Z025.datum257.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145788 : Fin 149155) 920219
    Elkies28.K28Z025.datum257.translatedRoot Elkies28.K28Z025.datum258.translatedRoot Elkies28.K28Z025.datum259.translatedRoot
    Elkies28.K28Z025.datum257.exponent Elkies28.K28Z025.datum258.exponent Elkies28.K28Z025.datum259.exponent
    Elkies28.K28Z025.datum257.root Elkies28.K28Z025.datum258.root Elkies28.K28Z025.datum259.root
    72674 72675 72676
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum257 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum257 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum257 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72674, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum258 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum258 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum258 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72675, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum259 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum259 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum259 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72676, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145788) =
      [(72674, 2), (72675, 2), (72676, 2)])

/-- Fully split scalar CSR row 145789, above 920273. -/
theorem row_145789 : ordinaryPi (FullData.A.row (145789 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 920273) := ⟨Elkies28.K28Z025.datum261.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145789 : Fin 149155) 920273
    Elkies28.K28Z025.datum261.translatedRoot Elkies28.K28Z025.datum262.translatedRoot Elkies28.K28Z025.datum263.translatedRoot
    Elkies28.K28Z025.datum261.exponent Elkies28.K28Z025.datum262.exponent Elkies28.K28Z025.datum263.exponent
    Elkies28.K28Z025.datum261.root Elkies28.K28Z025.datum262.root Elkies28.K28Z025.datum263.root
    72678 72679 72680
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum261 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum261 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum261 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72678, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum262 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum262 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum262 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72679, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum263 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum263 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum263 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72680, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145789) =
      [(72678, 2), (72679, 2), (72680, 2)])

/-- Fully split scalar CSR row 145790, above 920323. -/
theorem row_145790 : ordinaryPi (FullData.A.row (145790 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 920323) := ⟨Elkies28.K28Z025.datum266.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145790 : Fin 149155) 920323
    Elkies28.K28Z025.datum266.translatedRoot Elkies28.K28Z025.datum267.translatedRoot Elkies28.K28Z025.datum268.translatedRoot
    Elkies28.K28Z025.datum266.exponent Elkies28.K28Z025.datum267.exponent Elkies28.K28Z025.datum268.exponent
    Elkies28.K28Z025.datum266.root Elkies28.K28Z025.datum267.root Elkies28.K28Z025.datum268.root
    72683 72684 72685
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum266 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum266 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum266 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72683, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum267 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum267 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum267 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72684, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum268 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum268 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum268 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72685, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145790) =
      [(72683, 2), (72684, 2), (72685, 2)])

/-- Fully split scalar CSR row 145791, above 920377. -/
theorem row_145791 : ordinaryPi (FullData.A.row (145791 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 920377) := ⟨Elkies28.K28Z025.datum270.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145791 : Fin 149155) 920377
    Elkies28.K28Z025.datum270.translatedRoot Elkies28.K28Z025.datum271.translatedRoot Elkies28.K28Z025.datum272.translatedRoot
    Elkies28.K28Z025.datum270.exponent Elkies28.K28Z025.datum271.exponent Elkies28.K28Z025.datum272.exponent
    Elkies28.K28Z025.datum270.root Elkies28.K28Z025.datum271.root Elkies28.K28Z025.datum272.root
    72687 72688 72689
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum270 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum270 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum270 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72687, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum271 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum271 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum271 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72688, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum272 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum272 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum272 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72689, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145791) =
      [(72687, 2), (72688, 2), (72689, 2)])

/-- Fully split scalar CSR row 145792, above 920467. -/
theorem row_145792 : ordinaryPi (FullData.A.row (145792 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 920467) := ⟨Elkies28.K28Z025.datum277.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145792 : Fin 149155) 920467
    Elkies28.K28Z025.datum277.translatedRoot Elkies28.K28Z025.datum278.translatedRoot Elkies28.K28Z025.datum279.translatedRoot
    Elkies28.K28Z025.datum277.exponent Elkies28.K28Z025.datum278.exponent Elkies28.K28Z025.datum279.exponent
    Elkies28.K28Z025.datum277.root Elkies28.K28Z025.datum278.root Elkies28.K28Z025.datum279.root
    72694 72695 72696
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum277 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum277 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum277 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72694, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum278 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum278 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum278 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72695, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum279 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum279 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum279 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72696, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145792) =
      [(72694, 2), (72695, 2), (72696, 2)])

/-- Fully split scalar CSR row 145793, above 920519. -/
theorem row_145793 : ordinaryPi (FullData.A.row (145793 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 920519) := ⟨Elkies28.K28Z025.datum281.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145793 : Fin 149155) 920519
    Elkies28.K28Z025.datum281.translatedRoot Elkies28.K28Z025.datum282.translatedRoot Elkies28.K28Z025.datum283.translatedRoot
    Elkies28.K28Z025.datum281.exponent Elkies28.K28Z025.datum282.exponent Elkies28.K28Z025.datum283.exponent
    Elkies28.K28Z025.datum281.root Elkies28.K28Z025.datum282.root Elkies28.K28Z025.datum283.root
    72698 72699 72700
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum281 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum281 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum281 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72698, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum282 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum282 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum282 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72699, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum283 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum283 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum283 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72700, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145793) =
      [(72698, 2), (72699, 2), (72700, 2)])

/-- Fully split scalar CSR row 145794, above 920741. -/
theorem row_145794 : ordinaryPi (FullData.A.row (145794 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 920741) := ⟨Elkies28.K28Z025.datum290.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145794 : Fin 149155) 920741
    Elkies28.K28Z025.datum290.translatedRoot Elkies28.K28Z025.datum291.translatedRoot Elkies28.K28Z025.datum292.translatedRoot
    Elkies28.K28Z025.datum290.exponent Elkies28.K28Z025.datum291.exponent Elkies28.K28Z025.datum292.exponent
    Elkies28.K28Z025.datum290.root Elkies28.K28Z025.datum291.root Elkies28.K28Z025.datum292.root
    72707 72708 72709
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum290 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum290 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum290 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72707, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum291 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum291 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum291 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72708, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum292 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum292 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum292 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72709, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145794) =
      [(72707, 2), (72708, 2), (72709, 2)])

/-- Fully split scalar CSR row 145795, above 920761. -/
theorem row_145795 : ordinaryPi (FullData.A.row (145795 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 920761) := ⟨Elkies28.K28Z025.datum293.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145795 : Fin 149155) 920761
    Elkies28.K28Z025.datum293.translatedRoot Elkies28.K28Z025.datum294.translatedRoot Elkies28.K28Z025.datum295.translatedRoot
    Elkies28.K28Z025.datum293.exponent Elkies28.K28Z025.datum294.exponent Elkies28.K28Z025.datum295.exponent
    Elkies28.K28Z025.datum293.root Elkies28.K28Z025.datum294.root Elkies28.K28Z025.datum295.root
    72710 72711 72712
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum293 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum293 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum293 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72710, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum294 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum294 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum294 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72711, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum295 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum295 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum295 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72712, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145795) =
      [(72710, 2), (72711, 2), (72712, 2)])

/-- Fully split scalar CSR row 145796, above 920833. -/
theorem row_145796 : ordinaryPi (FullData.A.row (145796 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 920833) := ⟨Elkies28.K28Z025.datum300.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145796 : Fin 149155) 920833
    Elkies28.K28Z025.datum300.translatedRoot Elkies28.K28Z025.datum301.translatedRoot Elkies28.K28Z025.datum302.translatedRoot
    Elkies28.K28Z025.datum300.exponent Elkies28.K28Z025.datum301.exponent Elkies28.K28Z025.datum302.exponent
    Elkies28.K28Z025.datum300.root Elkies28.K28Z025.datum301.root Elkies28.K28Z025.datum302.root
    72717 72718 72719
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum300 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum300 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum300 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72717, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum301 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum301 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum301 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72718, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum302 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum302 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum302 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72719, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145796) =
      [(72717, 2), (72718, 2), (72719, 2)])

/-- Fully split scalar CSR row 145797, above 920947. -/
theorem row_145797 : ordinaryPi (FullData.A.row (145797 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 920947) := ⟨Elkies28.K28Z025.datum306.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145797 : Fin 149155) 920947
    Elkies28.K28Z025.datum306.translatedRoot Elkies28.K28Z025.datum307.translatedRoot Elkies28.K28Z025.datum308.translatedRoot
    Elkies28.K28Z025.datum306.exponent Elkies28.K28Z025.datum307.exponent Elkies28.K28Z025.datum308.exponent
    Elkies28.K28Z025.datum306.root Elkies28.K28Z025.datum307.root Elkies28.K28Z025.datum308.root
    72723 72724 72725
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum306 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum306 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum306 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72723, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum307 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum307 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum307 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72724, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum308 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum308 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum308 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72725, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145797) =
      [(72723, 2), (72724, 2), (72725, 2)])

/-- Fully split scalar CSR row 145798, above 921029. -/
theorem row_145798 : ordinaryPi (FullData.A.row (145798 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 921029) := ⟨Elkies28.K28Z025.datum315.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145798 : Fin 149155) 921029
    Elkies28.K28Z025.datum315.translatedRoot Elkies28.K28Z025.datum316.translatedRoot Elkies28.K28Z025.datum317.translatedRoot
    Elkies28.K28Z025.datum315.exponent Elkies28.K28Z025.datum316.exponent Elkies28.K28Z025.datum317.exponent
    Elkies28.K28Z025.datum315.root Elkies28.K28Z025.datum316.root Elkies28.K28Z025.datum317.root
    72732 72733 72734
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum315 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum315 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum315 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72732, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum316 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum316 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum316 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72733, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum317 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum317 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum317 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72734, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145798) =
      [(72732, 2), (72733, 2), (72734, 2)])

/-- Fully split scalar CSR row 145799, above 921407. -/
theorem row_145799 : ordinaryPi (FullData.A.row (145799 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 921407) := ⟨Elkies28.K28Z025.datum335.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145799 : Fin 149155) 921407
    Elkies28.K28Z025.datum335.translatedRoot Elkies28.K28Z025.datum336.translatedRoot Elkies28.K28Z025.datum337.translatedRoot
    Elkies28.K28Z025.datum335.exponent Elkies28.K28Z025.datum336.exponent Elkies28.K28Z025.datum337.exponent
    Elkies28.K28Z025.datum335.root Elkies28.K28Z025.datum336.root Elkies28.K28Z025.datum337.root
    72752 72753 72754
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum335 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum335 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum335 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72752, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum336 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum336 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum336 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72753, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum337 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum337 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum337 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72754, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145799) =
      [(72752, 2), (72753, 2), (72754, 2)])

/-- Fully split scalar CSR row 145800, above 921457. -/
theorem row_145800 : ordinaryPi (FullData.A.row (145800 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 921457) := ⟨Elkies28.K28Z025.datum339.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145800 : Fin 149155) 921457
    Elkies28.K28Z025.datum339.translatedRoot Elkies28.K28Z025.datum340.translatedRoot Elkies28.K28Z025.datum341.translatedRoot
    Elkies28.K28Z025.datum339.exponent Elkies28.K28Z025.datum340.exponent Elkies28.K28Z025.datum341.exponent
    Elkies28.K28Z025.datum339.root Elkies28.K28Z025.datum340.root Elkies28.K28Z025.datum341.root
    72756 72757 72758
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum339 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum339 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum339 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72756, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum340 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum340 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum340 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72757, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum341 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum341 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum341 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72758, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145800) =
      [(72756, 2), (72757, 2), (72758, 2)])

/-- Fully split scalar CSR row 145801, above 921491. -/
theorem row_145801 : ordinaryPi (FullData.A.row (145801 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 921491) := ⟨Elkies28.K28Z025.datum343.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145801 : Fin 149155) 921491
    Elkies28.K28Z025.datum343.translatedRoot Elkies28.K28Z025.datum344.translatedRoot Elkies28.K28Z025.datum345.translatedRoot
    Elkies28.K28Z025.datum343.exponent Elkies28.K28Z025.datum344.exponent Elkies28.K28Z025.datum345.exponent
    Elkies28.K28Z025.datum343.root Elkies28.K28Z025.datum344.root Elkies28.K28Z025.datum345.root
    72760 72761 72762
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum343 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum343 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum343 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72760, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum344 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum344 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum344 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72761, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum345 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum345 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum345 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72762, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145801) =
      [(72760, 2), (72761, 2), (72762, 2)])

/-- Fully split scalar CSR row 145802, above 921499. -/
theorem row_145802 : ordinaryPi (FullData.A.row (145802 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 921499) := ⟨Elkies28.K28Z025.datum347.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145802 : Fin 149155) 921499
    Elkies28.K28Z025.datum347.translatedRoot Elkies28.K28Z025.datum348.translatedRoot Elkies28.K28Z025.datum349.translatedRoot
    Elkies28.K28Z025.datum347.exponent Elkies28.K28Z025.datum348.exponent Elkies28.K28Z025.datum349.exponent
    Elkies28.K28Z025.datum347.root Elkies28.K28Z025.datum348.root Elkies28.K28Z025.datum349.root
    72764 72765 72766
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum347 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum347 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum347 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72764, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum348 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum348 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum348 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72765, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum349 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum349 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum349 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72766, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145802) =
      [(72764, 2), (72765, 2), (72766, 2)])

/-- Fully split scalar CSR row 145803, above 921629. -/
theorem row_145803 : ordinaryPi (FullData.A.row (145803 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 921629) := ⟨Elkies28.K28Z025.datum356.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145803 : Fin 149155) 921629
    Elkies28.K28Z025.datum356.translatedRoot Elkies28.K28Z025.datum357.translatedRoot Elkies28.K28Z025.datum358.translatedRoot
    Elkies28.K28Z025.datum356.exponent Elkies28.K28Z025.datum357.exponent Elkies28.K28Z025.datum358.exponent
    Elkies28.K28Z025.datum356.root Elkies28.K28Z025.datum357.root Elkies28.K28Z025.datum358.root
    72773 72774 72775
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum356 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum356 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum356 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72773, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum357 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum357 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum357 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72774, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum358 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum358 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum358 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72775, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145803) =
      [(72773, 2), (72774, 2), (72775, 2)])

/-- Fully split scalar CSR row 145804, above 921643. -/
theorem row_145804 : ordinaryPi (FullData.A.row (145804 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 921643) := ⟨Elkies28.K28Z025.datum360.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145804 : Fin 149155) 921643
    Elkies28.K28Z025.datum360.translatedRoot Elkies28.K28Z025.datum361.translatedRoot Elkies28.K28Z025.datum362.translatedRoot
    Elkies28.K28Z025.datum360.exponent Elkies28.K28Z025.datum361.exponent Elkies28.K28Z025.datum362.exponent
    Elkies28.K28Z025.datum360.root Elkies28.K28Z025.datum361.root Elkies28.K28Z025.datum362.root
    72777 72778 72779
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum360 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum360 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum360 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72777, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum361 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum361 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum361 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72778, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum362 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum362 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum362 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72779, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145804) =
      [(72777, 2), (72778, 2), (72779, 2)])

/-- Fully split scalar CSR row 145805, above 921737. -/
theorem row_145805 : ordinaryPi (FullData.A.row (145805 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 921737) := ⟨Elkies28.K28Z025.datum366.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145805 : Fin 149155) 921737
    Elkies28.K28Z025.datum366.translatedRoot Elkies28.K28Z025.datum367.translatedRoot Elkies28.K28Z025.datum368.translatedRoot
    Elkies28.K28Z025.datum366.exponent Elkies28.K28Z025.datum367.exponent Elkies28.K28Z025.datum368.exponent
    Elkies28.K28Z025.datum366.root Elkies28.K28Z025.datum367.root Elkies28.K28Z025.datum368.root
    72783 72784 72785
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum366 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum366 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum366 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72783, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum367 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum367 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum367 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72784, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum368 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum368 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum368 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72785, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145805) =
      [(72783, 2), (72784, 2), (72785, 2)])

/-- Fully split scalar CSR row 145806, above 921749. -/
theorem row_145806 : ordinaryPi (FullData.A.row (145806 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 921749) := ⟨Elkies28.K28Z025.datum370.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145806 : Fin 149155) 921749
    Elkies28.K28Z025.datum370.translatedRoot Elkies28.K28Z025.datum371.translatedRoot Elkies28.K28Z025.datum372.translatedRoot
    Elkies28.K28Z025.datum370.exponent Elkies28.K28Z025.datum371.exponent Elkies28.K28Z025.datum372.exponent
    Elkies28.K28Z025.datum370.root Elkies28.K28Z025.datum371.root Elkies28.K28Z025.datum372.root
    72787 72788 72789
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum370 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum370 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum370 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72787, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum371 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum371 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum371 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72788, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum372 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum372 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum372 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72789, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145806) =
      [(72787, 2), (72788, 2), (72789, 2)])

/-- Fully split scalar CSR row 145807, above 921751. -/
theorem row_145807 : ordinaryPi (FullData.A.row (145807 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 921751) := ⟨Elkies28.K28Z025.datum373.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145807 : Fin 149155) 921751
    Elkies28.K28Z025.datum373.translatedRoot Elkies28.K28Z025.datum374.translatedRoot Elkies28.K28Z025.datum375.translatedRoot
    Elkies28.K28Z025.datum373.exponent Elkies28.K28Z025.datum374.exponent Elkies28.K28Z025.datum375.exponent
    Elkies28.K28Z025.datum373.root Elkies28.K28Z025.datum374.root Elkies28.K28Z025.datum375.root
    72790 72791 72792
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum373 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum373 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum373 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72790, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum374 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum374 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum374 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72791, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum375 ∈ Elkies28.K28C363.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum375 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum375 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72792, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145807) =
      [(72790, 2), (72791, 2), (72792, 2)])

/-- Fully split scalar CSR row 145808, above 922037. -/
theorem row_145808 : ordinaryPi (FullData.A.row (145808 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 922037) := ⟨Elkies28.K28Z025.datum386.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145808 : Fin 149155) 922037
    Elkies28.K28Z025.datum386.translatedRoot Elkies28.K28Z025.datum387.translatedRoot Elkies28.K28Z025.datum388.translatedRoot
    Elkies28.K28Z025.datum386.exponent Elkies28.K28Z025.datum387.exponent Elkies28.K28Z025.datum388.exponent
    Elkies28.K28Z025.datum386.root Elkies28.K28Z025.datum387.root Elkies28.K28Z025.datum388.root
    72803 72804 72805
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum386 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum386 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum386 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72803, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum387 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum387 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum387 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72804, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum388 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum388 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum388 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72805, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145808) =
      [(72803, 2), (72804, 2), (72805, 2)])

/-- Fully split scalar CSR row 145809, above 922211. -/
theorem row_145809 : ordinaryPi (FullData.A.row (145809 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 922211) := ⟨Elkies28.K28Z025.datum398.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145809 : Fin 149155) 922211
    Elkies28.K28Z025.datum398.translatedRoot Elkies28.K28Z025.datum399.translatedRoot Elkies28.K28Z025.datum400.translatedRoot
    Elkies28.K28Z025.datum398.exponent Elkies28.K28Z025.datum399.exponent Elkies28.K28Z025.datum400.exponent
    Elkies28.K28Z025.datum398.root Elkies28.K28Z025.datum399.root Elkies28.K28Z025.datum400.root
    72815 72816 72817
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum398 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum398 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum398 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72815, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum399 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum399 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum399 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72816, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum400 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum400 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum400 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum400 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum400 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72817, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145809) =
      [(72815, 2), (72816, 2), (72817, 2)])

/-- Fully split scalar CSR row 145810, above 922237. -/
theorem row_145810 : ordinaryPi (FullData.A.row (145810 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 922237) := ⟨Elkies28.K28Z025.datum403.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145810 : Fin 149155) 922237
    Elkies28.K28Z025.datum403.translatedRoot Elkies28.K28Z025.datum404.translatedRoot Elkies28.K28Z025.datum405.translatedRoot
    Elkies28.K28Z025.datum403.exponent Elkies28.K28Z025.datum404.exponent Elkies28.K28Z025.datum405.exponent
    Elkies28.K28Z025.datum403.root Elkies28.K28Z025.datum404.root Elkies28.K28Z025.datum405.root
    72820 72821 72822
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum403 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum403 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum403 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum403 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum403 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72820, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum404 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum404 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum404 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum404 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum404 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72821, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum405 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum405 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum405 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum405 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum405 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72822, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145810) =
      [(72820, 2), (72821, 2), (72822, 2)])

/-- Fully split scalar CSR row 145811, above 922289. -/
theorem row_145811 : ordinaryPi (FullData.A.row (145811 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 922289) := ⟨Elkies28.K28Z025.datum407.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145811 : Fin 149155) 922289
    Elkies28.K28Z025.datum407.translatedRoot Elkies28.K28Z025.datum408.translatedRoot Elkies28.K28Z025.datum409.translatedRoot
    Elkies28.K28Z025.datum407.exponent Elkies28.K28Z025.datum408.exponent Elkies28.K28Z025.datum409.exponent
    Elkies28.K28Z025.datum407.root Elkies28.K28Z025.datum408.root Elkies28.K28Z025.datum409.root
    72824 72825 72826
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum407 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum407 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum407 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum407 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum407 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72824, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum408 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum408 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum408 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum408 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum408 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72825, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum409 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum409 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum409 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum409 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum409 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72826, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145811) =
      [(72824, 2), (72825, 2), (72826, 2)])

/-- Fully split scalar CSR row 145812, above 922303. -/
theorem row_145812 : ordinaryPi (FullData.A.row (145812 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 922303) := ⟨Elkies28.K28Z025.datum411.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145812 : Fin 149155) 922303
    Elkies28.K28Z025.datum411.translatedRoot Elkies28.K28Z025.datum412.translatedRoot Elkies28.K28Z025.datum413.translatedRoot
    Elkies28.K28Z025.datum411.exponent Elkies28.K28Z025.datum412.exponent Elkies28.K28Z025.datum413.exponent
    Elkies28.K28Z025.datum411.root Elkies28.K28Z025.datum412.root Elkies28.K28Z025.datum413.root
    72828 72829 72830
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum411 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum411 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum411 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum411 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum411 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72828, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum412 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum412 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum412 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum412 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum412 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72829, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum413 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum413 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum413 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum413 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum413 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72830, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145812) =
      [(72828, 2), (72829, 2), (72830, 2)])

/-- Fully split scalar CSR row 145813, above 922321. -/
theorem row_145813 : ordinaryPi (FullData.A.row (145813 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 922321) := ⟨Elkies28.K28Z025.datum415.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145813 : Fin 149155) 922321
    Elkies28.K28Z025.datum415.translatedRoot Elkies28.K28Z025.datum416.translatedRoot Elkies28.K28Z025.datum417.translatedRoot
    Elkies28.K28Z025.datum415.exponent Elkies28.K28Z025.datum416.exponent Elkies28.K28Z025.datum417.exponent
    Elkies28.K28Z025.datum415.root Elkies28.K28Z025.datum416.root Elkies28.K28Z025.datum417.root
    72832 72833 72834
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum415 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum415 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum415 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum415 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum415 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72832, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum416 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum416 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum416 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum416 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum416 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum417 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum417 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum417 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum417 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum417 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72834, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145813) =
      [(72832, 2), (72833, 2), (72834, 2)])

/-- Fully split scalar CSR row 145814, above 922463. -/
theorem row_145814 : ordinaryPi (FullData.A.row (145814 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 922463) := ⟨Elkies28.K28Z025.datum426.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145814 : Fin 149155) 922463
    Elkies28.K28Z025.datum426.translatedRoot Elkies28.K28Z025.datum427.translatedRoot Elkies28.K28Z025.datum428.translatedRoot
    Elkies28.K28Z025.datum426.exponent Elkies28.K28Z025.datum427.exponent Elkies28.K28Z025.datum428.exponent
    Elkies28.K28Z025.datum426.root Elkies28.K28Z025.datum427.root Elkies28.K28Z025.datum428.root
    72843 72844 72845
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum426 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum426 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum426 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum426 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum426 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72843, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum427 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum427 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum427 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum427 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum427 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72844, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum428 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum428 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum428 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum428 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum428 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72845, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145814) =
      [(72843, 2), (72844, 2), (72845, 2)])

/-- Fully split scalar CSR row 145815, above 922499. -/
theorem row_145815 : ordinaryPi (FullData.A.row (145815 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 922499) := ⟨Elkies28.K28Z025.datum431.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145815 : Fin 149155) 922499
    Elkies28.K28Z025.datum431.translatedRoot Elkies28.K28Z025.datum432.translatedRoot Elkies28.K28Z025.datum433.translatedRoot
    Elkies28.K28Z025.datum431.exponent Elkies28.K28Z025.datum432.exponent Elkies28.K28Z025.datum433.exponent
    Elkies28.K28Z025.datum431.root Elkies28.K28Z025.datum432.root Elkies28.K28Z025.datum433.root
    72848 72849 72850
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum431 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum431 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum431 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum431 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum431 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72848, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum432 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum432 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum432 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum432 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum432 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum433 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum433 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum433 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum433 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum433 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72850, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145815) =
      [(72848, 2), (72849, 2), (72850, 2)])

/-- Fully split scalar CSR row 145816, above 922513. -/
theorem row_145816 : ordinaryPi (FullData.A.row (145816 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 922513) := ⟨Elkies28.K28Z025.datum434.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145816 : Fin 149155) 922513
    Elkies28.K28Z025.datum434.translatedRoot Elkies28.K28Z025.datum435.translatedRoot Elkies28.K28Z025.datum436.translatedRoot
    Elkies28.K28Z025.datum434.exponent Elkies28.K28Z025.datum435.exponent Elkies28.K28Z025.datum436.exponent
    Elkies28.K28Z025.datum434.root Elkies28.K28Z025.datum435.root Elkies28.K28Z025.datum436.root
    72851 72852 72853
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum434 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum434 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum434 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum434 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum434 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72851, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum435 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum435 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum435 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum435 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum435 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72852, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum436 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum436 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum436 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum436 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum436 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72853, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145816) =
      [(72851, 2), (72852, 2), (72853, 2)])

/-- Fully split scalar CSR row 145817, above 922561. -/
theorem row_145817 : ordinaryPi (FullData.A.row (145817 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 922561) := ⟨Elkies28.K28Z025.datum439.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145817 : Fin 149155) 922561
    Elkies28.K28Z025.datum439.translatedRoot Elkies28.K28Z025.datum440.translatedRoot Elkies28.K28Z025.datum441.translatedRoot
    Elkies28.K28Z025.datum439.exponent Elkies28.K28Z025.datum440.exponent Elkies28.K28Z025.datum441.exponent
    Elkies28.K28Z025.datum439.root Elkies28.K28Z025.datum440.root Elkies28.K28Z025.datum441.root
    72856 72857 72858
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum439 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum439 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum439 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum439 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum439 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72856, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum440 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum440 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum440 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum440 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum440 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72857, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum441 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum441 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum441 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum441 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum441 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72858, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145817) =
      [(72856, 2), (72857, 2), (72858, 2)])

/-- Fully split scalar CSR row 145818, above 922619. -/
theorem row_145818 : ordinaryPi (FullData.A.row (145818 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 922619) := ⟨Elkies28.K28Z025.datum444.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145818 : Fin 149155) 922619
    Elkies28.K28Z025.datum444.translatedRoot Elkies28.K28Z025.datum445.translatedRoot Elkies28.K28Z025.datum446.translatedRoot
    Elkies28.K28Z025.datum444.exponent Elkies28.K28Z025.datum445.exponent Elkies28.K28Z025.datum446.exponent
    Elkies28.K28Z025.datum444.root Elkies28.K28Z025.datum445.root Elkies28.K28Z025.datum446.root
    72861 72862 72863
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum444 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum444 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum444 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum444 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum444 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72861, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum445 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum445 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum445 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum445 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum445 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72862, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum446 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum446 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum446 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum446 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum446 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72863, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145818) =
      [(72861, 2), (72862, 2), (72863, 2)])

/-- Fully split scalar CSR row 145819, above 922681. -/
theorem row_145819 : ordinaryPi (FullData.A.row (145819 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 922681) := ⟨Elkies28.K28Z025.datum454.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145819 : Fin 149155) 922681
    Elkies28.K28Z025.datum454.translatedRoot Elkies28.K28Z025.datum455.translatedRoot Elkies28.K28Z025.datum456.translatedRoot
    Elkies28.K28Z025.datum454.exponent Elkies28.K28Z025.datum455.exponent Elkies28.K28Z025.datum456.exponent
    Elkies28.K28Z025.datum454.root Elkies28.K28Z025.datum455.root Elkies28.K28Z025.datum456.root
    72871 72872 72873
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum454 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum454 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum454 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum454 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum454 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72871, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum455 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum455 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum455 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum455 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum455 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72872, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum456 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum456 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum456 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum456 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum456 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72873, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145819) =
      [(72871, 2), (72872, 2), (72873, 2)])

/-- Fully split scalar CSR row 145820, above 922741. -/
theorem row_145820 : ordinaryPi (FullData.A.row (145820 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 922741) := ⟨Elkies28.K28Z025.datum460.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145820 : Fin 149155) 922741
    Elkies28.K28Z025.datum460.translatedRoot Elkies28.K28Z025.datum461.translatedRoot Elkies28.K28Z025.datum462.translatedRoot
    Elkies28.K28Z025.datum460.exponent Elkies28.K28Z025.datum461.exponent Elkies28.K28Z025.datum462.exponent
    Elkies28.K28Z025.datum460.root Elkies28.K28Z025.datum461.root Elkies28.K28Z025.datum462.root
    72877 72878 72879
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum460 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum460 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum460 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum460 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum460 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72877, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum461 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum461 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum461 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum461 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum461 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72878, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum462 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum462 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum462 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum462 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum462 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72879, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145820) =
      [(72877, 2), (72878, 2), (72879, 2)])

/-- Fully split scalar CSR row 145821, above 922781. -/
theorem row_145821 : ordinaryPi (FullData.A.row (145821 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 922781) := ⟨Elkies28.K28Z025.datum463.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145821 : Fin 149155) 922781
    Elkies28.K28Z025.datum463.translatedRoot Elkies28.K28Z025.datum464.translatedRoot Elkies28.K28Z025.datum465.translatedRoot
    Elkies28.K28Z025.datum463.exponent Elkies28.K28Z025.datum464.exponent Elkies28.K28Z025.datum465.exponent
    Elkies28.K28Z025.datum463.root Elkies28.K28Z025.datum464.root Elkies28.K28Z025.datum465.root
    72880 72881 72882
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum463 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum463 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum463 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum463 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum463 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72880, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum464 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum464 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum464 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum464 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum464 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72881, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum465 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum465 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum465 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum465 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum465 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72882, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145821) =
      [(72880, 2), (72881, 2), (72882, 2)])

/-- Fully split scalar CSR row 145822, above 923249. -/
theorem row_145822 : ordinaryPi (FullData.A.row (145822 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 923249) := ⟨Elkies28.K28Z025.datum482.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145822 : Fin 149155) 923249
    Elkies28.K28Z025.datum482.translatedRoot Elkies28.K28Z025.datum483.translatedRoot Elkies28.K28Z025.datum484.translatedRoot
    Elkies28.K28Z025.datum482.exponent Elkies28.K28Z025.datum483.exponent Elkies28.K28Z025.datum484.exponent
    Elkies28.K28Z025.datum482.root Elkies28.K28Z025.datum483.root Elkies28.K28Z025.datum484.root
    72899 72900 72901
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum482 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum482 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum482 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum482 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum482 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72899, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum483 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum483 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum483 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum483 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum483 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72900, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum484 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum484 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum484 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum484 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum484 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72901, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145822) =
      [(72899, 2), (72900, 2), (72901, 2)])

/-- Fully split scalar CSR row 145823, above 923311. -/
theorem row_145823 : ordinaryPi (FullData.A.row (145823 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 923311) := ⟨Elkies28.K28Z025.datum485.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145823 : Fin 149155) 923311
    Elkies28.K28Z025.datum485.translatedRoot Elkies28.K28Z025.datum486.translatedRoot Elkies28.K28Z025.datum487.translatedRoot
    Elkies28.K28Z025.datum485.exponent Elkies28.K28Z025.datum486.exponent Elkies28.K28Z025.datum487.exponent
    Elkies28.K28Z025.datum485.root Elkies28.K28Z025.datum486.root Elkies28.K28Z025.datum487.root
    72902 72903 72904
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum485 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum485 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum485 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum485 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum485 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72902, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum486 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum486 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum486 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum486 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum486 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72903, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum487 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum487 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum487 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum487 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum487 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72904, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145823) =
      [(72902, 2), (72903, 2), (72904, 2)])

/-- Fully split scalar CSR row 145824, above 923441. -/
theorem row_145824 : ordinaryPi (FullData.A.row (145824 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 923441) := ⟨Elkies28.K28Z025.datum493.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145824 : Fin 149155) 923441
    Elkies28.K28Z025.datum493.translatedRoot Elkies28.K28Z025.datum494.translatedRoot Elkies28.K28Z025.datum495.translatedRoot
    Elkies28.K28Z025.datum493.exponent Elkies28.K28Z025.datum494.exponent Elkies28.K28Z025.datum495.exponent
    Elkies28.K28Z025.datum493.root Elkies28.K28Z025.datum494.root Elkies28.K28Z025.datum495.root
    72910 72911 72912
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum493 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum493 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum493 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum493 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum493 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72910, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum494 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum494 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum494 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum494 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum494 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72911, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum495 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum495 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum495 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum495 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum495 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72912, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145824) =
      [(72910, 2), (72911, 2), (72912, 2)])

/-- Fully split scalar CSR row 145825, above 923471. -/
theorem row_145825 : ordinaryPi (FullData.A.row (145825 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 923471) := ⟨Elkies28.K28Z025.datum497.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145825 : Fin 149155) 923471
    Elkies28.K28Z025.datum497.translatedRoot Elkies28.K28Z025.datum498.translatedRoot Elkies28.K28Z025.datum499.translatedRoot
    Elkies28.K28Z025.datum497.exponent Elkies28.K28Z025.datum498.exponent Elkies28.K28Z025.datum499.exponent
    Elkies28.K28Z025.datum497.root Elkies28.K28Z025.datum498.root Elkies28.K28Z025.datum499.root
    72914 72915 72916
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum497 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum497 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum497 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum497 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum497 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72914, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum498 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum498 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum498 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum498 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum498 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72915, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum499 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum499 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum499 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum499 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum499 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72916, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145825) =
      [(72914, 2), (72915, 2), (72916, 2)])

/-- Fully split scalar CSR row 145826, above 923641. -/
theorem row_145826 : ordinaryPi (FullData.A.row (145826 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 923641) := ⟨Elkies28.K28Z025.datum510.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145826 : Fin 149155) 923641
    Elkies28.K28Z025.datum510.translatedRoot Elkies28.K28Z025.datum511.translatedRoot Elkies28.K28Z025.datum512.translatedRoot
    Elkies28.K28Z025.datum510.exponent Elkies28.K28Z025.datum511.exponent Elkies28.K28Z025.datum512.exponent
    Elkies28.K28Z025.datum510.root Elkies28.K28Z025.datum511.root Elkies28.K28Z025.datum512.root
    72927 72928 72929
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum510 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum510 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum510 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum510 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum510 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72927, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum511 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum511 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum511 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum511 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum511 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72928, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum512 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum512 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum512 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum512 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum512 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72929, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145826) =
      [(72927, 2), (72928, 2), (72929, 2)])

/-- Fully split scalar CSR row 145827, above 923939. -/
theorem row_145827 : ordinaryPi (FullData.A.row (145827 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 923939) := ⟨Elkies28.K28Z025.datum526.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145827 : Fin 149155) 923939
    Elkies28.K28Z025.datum526.translatedRoot Elkies28.K28Z025.datum527.translatedRoot Elkies28.K28Z025.datum528.translatedRoot
    Elkies28.K28Z025.datum526.exponent Elkies28.K28Z025.datum527.exponent Elkies28.K28Z025.datum528.exponent
    Elkies28.K28Z025.datum526.root Elkies28.K28Z025.datum527.root Elkies28.K28Z025.datum528.root
    72943 72944 72945
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum526 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum526 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum526 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum526 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum526 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72943, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum527 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum527 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum527 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum527 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum527 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72944, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum528 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum528 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum528 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum528 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum528 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72945, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145827) =
      [(72943, 2), (72944, 2), (72945, 2)])

/-- Fully split scalar CSR row 145828, above 923959. -/
theorem row_145828 : ordinaryPi (FullData.A.row (145828 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 923959) := ⟨Elkies28.K28Z025.datum531.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145828 : Fin 149155) 923959
    Elkies28.K28Z025.datum531.translatedRoot Elkies28.K28Z025.datum532.translatedRoot Elkies28.K28Z025.datum533.translatedRoot
    Elkies28.K28Z025.datum531.exponent Elkies28.K28Z025.datum532.exponent Elkies28.K28Z025.datum533.exponent
    Elkies28.K28Z025.datum531.root Elkies28.K28Z025.datum532.root Elkies28.K28Z025.datum533.root
    72948 72949 72950
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum531 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum531 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum531 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum531 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum531 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72948, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum532 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum532 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum532 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum532 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum532 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72949, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum533 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum533 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum533 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum533 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum533 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72950, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145828) =
      [(72948, 2), (72949, 2), (72950, 2)])

/-- Fully split scalar CSR row 145829, above 924059. -/
theorem row_145829 : ordinaryPi (FullData.A.row (145829 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 924059) := ⟨Elkies28.K28Z025.datum537.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145829 : Fin 149155) 924059
    Elkies28.K28Z025.datum537.translatedRoot Elkies28.K28Z025.datum538.translatedRoot Elkies28.K28Z025.datum539.translatedRoot
    Elkies28.K28Z025.datum537.exponent Elkies28.K28Z025.datum538.exponent Elkies28.K28Z025.datum539.exponent
    Elkies28.K28Z025.datum537.root Elkies28.K28Z025.datum538.root Elkies28.K28Z025.datum539.root
    72954 72955 72956
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum537 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum537 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum537 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum537 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum537 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72954, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum538 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum538 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum538 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum538 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum538 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72955, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum539 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum539 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum539 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum539 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum539 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72956, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145829) =
      [(72954, 2), (72955, 2), (72956, 2)])

/-- Fully split scalar CSR row 145830, above 924083. -/
theorem row_145830 : ordinaryPi (FullData.A.row (145830 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 924083) := ⟨Elkies28.K28Z025.datum541.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145830 : Fin 149155) 924083
    Elkies28.K28Z025.datum541.translatedRoot Elkies28.K28Z025.datum542.translatedRoot Elkies28.K28Z025.datum543.translatedRoot
    Elkies28.K28Z025.datum541.exponent Elkies28.K28Z025.datum542.exponent Elkies28.K28Z025.datum543.exponent
    Elkies28.K28Z025.datum541.root Elkies28.K28Z025.datum542.root Elkies28.K28Z025.datum543.root
    72958 72959 72960
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum541 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum541 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum541 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum541 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum541 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72958, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum542 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum542 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum542 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum542 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum542 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72959, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum543 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum543 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum543 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum543 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum543 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72960, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145830) =
      [(72958, 2), (72959, 2), (72960, 2)])

/-- Fully split scalar CSR row 145831, above 924191. -/
theorem row_145831 : ordinaryPi (FullData.A.row (145831 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 924191) := ⟨Elkies28.K28Z025.datum546.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145831 : Fin 149155) 924191
    Elkies28.K28Z025.datum546.translatedRoot Elkies28.K28Z025.datum547.translatedRoot Elkies28.K28Z025.datum548.translatedRoot
    Elkies28.K28Z025.datum546.exponent Elkies28.K28Z025.datum547.exponent Elkies28.K28Z025.datum548.exponent
    Elkies28.K28Z025.datum546.root Elkies28.K28Z025.datum547.root Elkies28.K28Z025.datum548.root
    72963 72964 72965
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum546 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum546 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum546 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum546 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum546 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72963, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum547 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum547 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum547 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum547 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum547 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72964, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum548 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum548 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum548 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum548 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum548 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72965, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145831) =
      [(72963, 2), (72964, 2), (72965, 2)])

/-- Fully split scalar CSR row 145832, above 924241. -/
theorem row_145832 : ordinaryPi (FullData.A.row (145832 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 924241) := ⟨Elkies28.K28Z025.datum550.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145832 : Fin 149155) 924241
    Elkies28.K28Z025.datum550.translatedRoot Elkies28.K28Z025.datum551.translatedRoot Elkies28.K28Z025.datum552.translatedRoot
    Elkies28.K28Z025.datum550.exponent Elkies28.K28Z025.datum551.exponent Elkies28.K28Z025.datum552.exponent
    Elkies28.K28Z025.datum550.root Elkies28.K28Z025.datum551.root Elkies28.K28Z025.datum552.root
    72967 72968 72969
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum550 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum550 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum550 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum550 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum550 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72967, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum551 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum551 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum551 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum551 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum551 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72968, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum552 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum552 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum552 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum552 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum552 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72969, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145832) =
      [(72967, 2), (72968, 2), (72969, 2)])

/-- Fully split scalar CSR row 145833, above 924281. -/
theorem row_145833 : ordinaryPi (FullData.A.row (145833 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 924281) := ⟨Elkies28.K28Z025.datum554.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145833 : Fin 149155) 924281
    Elkies28.K28Z025.datum554.translatedRoot Elkies28.K28Z025.datum555.translatedRoot Elkies28.K28Z025.datum556.translatedRoot
    Elkies28.K28Z025.datum554.exponent Elkies28.K28Z025.datum555.exponent Elkies28.K28Z025.datum556.exponent
    Elkies28.K28Z025.datum554.root Elkies28.K28Z025.datum555.root Elkies28.K28Z025.datum556.root
    72971 72972 72973
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum554 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum554 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum554 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum554 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum554 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72971, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum555 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum555 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum555 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum555 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum555 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72972, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum556 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum556 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum556 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum556 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum556 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72973, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145833) =
      [(72971, 2), (72972, 2), (72973, 2)])

/-- Fully split scalar CSR row 145834, above 924283. -/
theorem row_145834 : ordinaryPi (FullData.A.row (145834 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 924283) := ⟨Elkies28.K28Z025.datum557.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145834 : Fin 149155) 924283
    Elkies28.K28Z025.datum557.translatedRoot Elkies28.K28Z025.datum558.translatedRoot Elkies28.K28Z025.datum559.translatedRoot
    Elkies28.K28Z025.datum557.exponent Elkies28.K28Z025.datum558.exponent Elkies28.K28Z025.datum559.exponent
    Elkies28.K28Z025.datum557.root Elkies28.K28Z025.datum558.root Elkies28.K28Z025.datum559.root
    72974 72975 72976
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum557 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum557 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum557 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum557 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum557 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72974, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum558 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum558 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum558 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum558 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum558 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72975, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum559 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum559 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum559 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum559 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum559 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72976, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145834) =
      [(72974, 2), (72975, 2), (72976, 2)])

/-- Fully split scalar CSR row 145835, above 924551. -/
theorem row_145835 : ordinaryPi (FullData.A.row (145835 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 924551) := ⟨Elkies28.K28Z025.datum574.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145835 : Fin 149155) 924551
    Elkies28.K28Z025.datum574.translatedRoot Elkies28.K28Z025.datum575.translatedRoot Elkies28.K28Z025.datum576.translatedRoot
    Elkies28.K28Z025.datum574.exponent Elkies28.K28Z025.datum575.exponent Elkies28.K28Z025.datum576.exponent
    Elkies28.K28Z025.datum574.root Elkies28.K28Z025.datum575.root Elkies28.K28Z025.datum576.root
    72991 72992 72993
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum574 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum574 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum574 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum574 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum574 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72991, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum575 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum575 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum575 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum575 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum575 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72992, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum576 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum576 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum576 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum576 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum576 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72993, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145835) =
      [(72991, 2), (72992, 2), (72993, 2)])

/-- Fully split scalar CSR row 145836, above 924601. -/
theorem row_145836 : ordinaryPi (FullData.A.row (145836 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 924601) := ⟨Elkies28.K28Z025.datum577.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145836 : Fin 149155) 924601
    Elkies28.K28Z025.datum577.translatedRoot Elkies28.K28Z025.datum578.translatedRoot Elkies28.K28Z025.datum579.translatedRoot
    Elkies28.K28Z025.datum577.exponent Elkies28.K28Z025.datum578.exponent Elkies28.K28Z025.datum579.exponent
    Elkies28.K28Z025.datum577.root Elkies28.K28Z025.datum578.root Elkies28.K28Z025.datum579.root
    72994 72995 72996
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum577 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum577 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum577 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum577 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum577 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72994, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum578 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum578 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum578 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum578 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum578 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72995, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum579 ∈ Elkies28.K28C364.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum579 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum579 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum579 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum579 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72996, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145836) =
      [(72994, 2), (72995, 2), (72996, 2)])

/-- Fully split scalar CSR row 145837, above 924743. -/
theorem row_145837 : ordinaryPi (FullData.A.row (145837 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 924743) := ⟨Elkies28.K28Z025.datum586.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145837 : Fin 149155) 924743
    Elkies28.K28Z025.datum586.translatedRoot Elkies28.K28Z025.datum587.translatedRoot Elkies28.K28Z025.datum588.translatedRoot
    Elkies28.K28Z025.datum586.exponent Elkies28.K28Z025.datum587.exponent Elkies28.K28Z025.datum588.exponent
    Elkies28.K28Z025.datum586.root Elkies28.K28Z025.datum587.root Elkies28.K28Z025.datum588.root
    73003 73004 73005
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum586 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum586 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum586 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum586 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum586 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73003, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum587 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum587 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum587 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum587 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum587 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73004, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum588 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum588 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum588 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum588 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum588 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73005, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145837) =
      [(73003, 2), (73004, 2), (73005, 2)])

/-- Fully split scalar CSR row 145838, above 924757. -/
theorem row_145838 : ordinaryPi (FullData.A.row (145838 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 924757) := ⟨Elkies28.K28Z025.datum590.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145838 : Fin 149155) 924757
    Elkies28.K28Z025.datum590.translatedRoot Elkies28.K28Z025.datum591.translatedRoot Elkies28.K28Z025.datum592.translatedRoot
    Elkies28.K28Z025.datum590.exponent Elkies28.K28Z025.datum591.exponent Elkies28.K28Z025.datum592.exponent
    Elkies28.K28Z025.datum590.root Elkies28.K28Z025.datum591.root Elkies28.K28Z025.datum592.root
    73007 73008 73009
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum590 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum590 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum590 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum590 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum590 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73007, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum591 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum591 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum591 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum591 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum591 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73008, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum592 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum592 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum592 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum592 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum592 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73009, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145838) =
      [(73007, 2), (73008, 2), (73009, 2)])

/-- Fully split scalar CSR row 145839, above 924779. -/
theorem row_145839 : ordinaryPi (FullData.A.row (145839 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 924779) := ⟨Elkies28.K28Z025.datum595.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145839 : Fin 149155) 924779
    Elkies28.K28Z025.datum595.translatedRoot Elkies28.K28Z025.datum596.translatedRoot Elkies28.K28Z025.datum597.translatedRoot
    Elkies28.K28Z025.datum595.exponent Elkies28.K28Z025.datum596.exponent Elkies28.K28Z025.datum597.exponent
    Elkies28.K28Z025.datum595.root Elkies28.K28Z025.datum596.root Elkies28.K28Z025.datum597.root
    73012 73013 73014
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum595 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum595 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum595 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum595 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum595 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73012, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum596 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum596 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum596 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum596 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum596 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73013, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum597 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum597 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum597 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum597 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum597 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73014, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145839) =
      [(73012, 2), (73013, 2), (73014, 2)])

/-- Fully split scalar CSR row 145840, above 924809. -/
theorem row_145840 : ordinaryPi (FullData.A.row (145840 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 924809) := ⟨Elkies28.K28Z025.datum599.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145840 : Fin 149155) 924809
    Elkies28.K28Z025.datum599.translatedRoot Elkies28.K28Z025.datum600.translatedRoot Elkies28.K28Z025.datum601.translatedRoot
    Elkies28.K28Z025.datum599.exponent Elkies28.K28Z025.datum600.exponent Elkies28.K28Z025.datum601.exponent
    Elkies28.K28Z025.datum599.root Elkies28.K28Z025.datum600.root Elkies28.K28Z025.datum601.root
    73016 73017 73018
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum599 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum599 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum599 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum599 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum599 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73016, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum600 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum600 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum600 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum600 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum600 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73017, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum601 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum601 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum601 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum601 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum601 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73018, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145840) =
      [(73016, 2), (73017, 2), (73018, 2)])

/-- Fully split scalar CSR row 145841, above 924907. -/
theorem row_145841 : ordinaryPi (FullData.A.row (145841 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 924907) := ⟨Elkies28.K28Z025.datum605.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145841 : Fin 149155) 924907
    Elkies28.K28Z025.datum605.translatedRoot Elkies28.K28Z025.datum606.translatedRoot Elkies28.K28Z025.datum607.translatedRoot
    Elkies28.K28Z025.datum605.exponent Elkies28.K28Z025.datum606.exponent Elkies28.K28Z025.datum607.exponent
    Elkies28.K28Z025.datum605.root Elkies28.K28Z025.datum606.root Elkies28.K28Z025.datum607.root
    73022 73023 73024
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum605 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum605 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum605 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum605 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum605 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73022, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum606 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum606 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum606 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum606 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum606 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73023, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum607 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum607 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum607 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum607 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum607 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73024, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145841) =
      [(73022, 2), (73023, 2), (73024, 2)])

/-- Fully split scalar CSR row 145842, above 925033. -/
theorem row_145842 : ordinaryPi (FullData.A.row (145842 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 925033) := ⟨Elkies28.K28Z025.datum610.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145842 : Fin 149155) 925033
    Elkies28.K28Z025.datum610.translatedRoot Elkies28.K28Z025.datum611.translatedRoot Elkies28.K28Z025.datum612.translatedRoot
    Elkies28.K28Z025.datum610.exponent Elkies28.K28Z025.datum611.exponent Elkies28.K28Z025.datum612.exponent
    Elkies28.K28Z025.datum610.root Elkies28.K28Z025.datum611.root Elkies28.K28Z025.datum612.root
    73027 73028 73029
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum610 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum610 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum610 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum610 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum610 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73027, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum611 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum611 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum611 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum611 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum611 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73028, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum612 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum612 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum612 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum612 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum612 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73029, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145842) =
      [(73027, 2), (73028, 2), (73029, 2)])

/-- Fully split scalar CSR row 145843, above 925237. -/
theorem row_145843 : ordinaryPi (FullData.A.row (145843 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 925237) := ⟨Elkies28.K28Z025.datum622.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145843 : Fin 149155) 925237
    Elkies28.K28Z025.datum622.translatedRoot Elkies28.K28Z025.datum623.translatedRoot Elkies28.K28Z025.datum624.translatedRoot
    Elkies28.K28Z025.datum622.exponent Elkies28.K28Z025.datum623.exponent Elkies28.K28Z025.datum624.exponent
    Elkies28.K28Z025.datum622.root Elkies28.K28Z025.datum623.root Elkies28.K28Z025.datum624.root
    73039 73040 73041
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum622 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum622 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum622 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum622 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum622 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73039, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum623 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum623 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum623 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum623 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum623 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73040, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum624 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum624 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum624 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum624 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum624 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73041, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145843) =
      [(73039, 2), (73040, 2), (73041, 2)])

/-- Fully split scalar CSR row 145844, above 925391. -/
theorem row_145844 : ordinaryPi (FullData.A.row (145844 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 925391) := ⟨Elkies28.K28Z025.datum631.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145844 : Fin 149155) 925391
    Elkies28.K28Z025.datum631.translatedRoot Elkies28.K28Z025.datum632.translatedRoot Elkies28.K28Z025.datum633.translatedRoot
    Elkies28.K28Z025.datum631.exponent Elkies28.K28Z025.datum632.exponent Elkies28.K28Z025.datum633.exponent
    Elkies28.K28Z025.datum631.root Elkies28.K28Z025.datum632.root Elkies28.K28Z025.datum633.root
    73048 73049 73050
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum631 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum631 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum631 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum631 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum631 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73048, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum632 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum632 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum632 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum632 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum632 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73049, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum633 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum633 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum633 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum633 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum633 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73050, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145844) =
      [(73048, 2), (73049, 2), (73050, 2)])

/-- Fully split scalar CSR row 145845, above 925607. -/
theorem row_145845 : ordinaryPi (FullData.A.row (145845 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 925607) := ⟨Elkies28.K28Z025.datum644.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145845 : Fin 149155) 925607
    Elkies28.K28Z025.datum644.translatedRoot Elkies28.K28Z025.datum645.translatedRoot Elkies28.K28Z025.datum646.translatedRoot
    Elkies28.K28Z025.datum644.exponent Elkies28.K28Z025.datum645.exponent Elkies28.K28Z025.datum646.exponent
    Elkies28.K28Z025.datum644.root Elkies28.K28Z025.datum645.root Elkies28.K28Z025.datum646.root
    73061 73062 73063
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum644 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum644 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum644 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum644 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum644 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73061, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum645 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum645 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum645 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum645 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum645 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73062, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum646 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum646 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum646 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum646 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum646 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73063, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145845) =
      [(73061, 2), (73062, 2), (73063, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
