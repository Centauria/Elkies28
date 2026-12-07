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
/-- Fully split scalar CSR row 148746, above 1166947. -/
theorem row_148746 : ordinaryPi (FullData.A.row (148746 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1166947) := ⟨Elkies28.K28Z043.datum030.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148746 : Fin 149155) 1166947
    Elkies28.K28Z043.datum030.translatedRoot Elkies28.K28Z043.datum031.translatedRoot Elkies28.K28Z043.datum032.translatedRoot
    Elkies28.K28Z043.datum030.exponent Elkies28.K28Z043.datum031.exponent Elkies28.K28Z043.datum032.exponent
    Elkies28.K28Z043.datum030.root Elkies28.K28Z043.datum031.root Elkies28.K28Z043.datum032.root
    90447 90448 90449
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum030 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum030 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum030 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90447, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum031 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum031 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum031 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90448, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum032 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum032 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum032 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90449, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148746) =
      [(90447, 2), (90448, 2), (90449, 2)])

/-- Fully split scalar CSR row 148747, above 1166953. -/
theorem row_148747 : ordinaryPi (FullData.A.row (148747 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1166953) := ⟨Elkies28.K28Z043.datum033.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148747 : Fin 149155) 1166953
    Elkies28.K28Z043.datum033.translatedRoot Elkies28.K28Z043.datum034.translatedRoot Elkies28.K28Z043.datum035.translatedRoot
    Elkies28.K28Z043.datum033.exponent Elkies28.K28Z043.datum034.exponent Elkies28.K28Z043.datum035.exponent
    Elkies28.K28Z043.datum033.root Elkies28.K28Z043.datum034.root Elkies28.K28Z043.datum035.root
    90450 90451 90452
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum033 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum033 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum033 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90450, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum034 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum034 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum034 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90451, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum035 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum035 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum035 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90452, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148747) =
      [(90450, 2), (90451, 2), (90452, 2)])

/-- Fully split scalar CSR row 148748, above 1167139. -/
theorem row_148748 : ordinaryPi (FullData.A.row (148748 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1167139) := ⟨Elkies28.K28Z043.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148748 : Fin 149155) 1167139
    Elkies28.K28Z043.datum041.translatedRoot Elkies28.K28Z043.datum042.translatedRoot Elkies28.K28Z043.datum043.translatedRoot
    Elkies28.K28Z043.datum041.exponent Elkies28.K28Z043.datum042.exponent Elkies28.K28Z043.datum043.exponent
    Elkies28.K28Z043.datum041.root Elkies28.K28Z043.datum042.root Elkies28.K28Z043.datum043.root
    90458 90459 90460
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum041 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum041 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum041 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90458, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum042 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum042 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum042 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90459, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum043 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum043 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum043 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90460, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148748) =
      [(90458, 2), (90459, 2), (90460, 2)])

/-- Fully split scalar CSR row 148749, above 1167167. -/
theorem row_148749 : ordinaryPi (FullData.A.row (148749 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1167167) := ⟨Elkies28.K28Z043.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148749 : Fin 149155) 1167167
    Elkies28.K28Z043.datum046.translatedRoot Elkies28.K28Z043.datum047.translatedRoot Elkies28.K28Z043.datum048.translatedRoot
    Elkies28.K28Z043.datum046.exponent Elkies28.K28Z043.datum047.exponent Elkies28.K28Z043.datum048.exponent
    Elkies28.K28Z043.datum046.root Elkies28.K28Z043.datum047.root Elkies28.K28Z043.datum048.root
    90463 90464 90465
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum046 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum046 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum046 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90463, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum047 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum047 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum047 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90464, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum048 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum048 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum048 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90465, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148749) =
      [(90463, 2), (90464, 2), (90465, 2)])

/-- Fully split scalar CSR row 148750, above 1167211. -/
theorem row_148750 : ordinaryPi (FullData.A.row (148750 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1167211) := ⟨Elkies28.K28Z043.datum050.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148750 : Fin 149155) 1167211
    Elkies28.K28Z043.datum050.translatedRoot Elkies28.K28Z043.datum051.translatedRoot Elkies28.K28Z043.datum052.translatedRoot
    Elkies28.K28Z043.datum050.exponent Elkies28.K28Z043.datum051.exponent Elkies28.K28Z043.datum052.exponent
    Elkies28.K28Z043.datum050.root Elkies28.K28Z043.datum051.root Elkies28.K28Z043.datum052.root
    90467 90468 90469
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum050 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum050 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum050 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90467, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum051 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum051 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum051 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90468, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum052 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum052 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum052 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90469, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148750) =
      [(90467, 2), (90468, 2), (90469, 2)])

/-- Fully split scalar CSR row 148751, above 1167307. -/
theorem row_148751 : ordinaryPi (FullData.A.row (148751 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1167307) := ⟨Elkies28.K28Z043.datum056.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148751 : Fin 149155) 1167307
    Elkies28.K28Z043.datum056.translatedRoot Elkies28.K28Z043.datum057.translatedRoot Elkies28.K28Z043.datum058.translatedRoot
    Elkies28.K28Z043.datum056.exponent Elkies28.K28Z043.datum057.exponent Elkies28.K28Z043.datum058.exponent
    Elkies28.K28Z043.datum056.root Elkies28.K28Z043.datum057.root Elkies28.K28Z043.datum058.root
    90473 90474 90475
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum056 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum056 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum056 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90473, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum057 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum057 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum057 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90474, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum058 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum058 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum058 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90475, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148751) =
      [(90473, 2), (90474, 2), (90475, 2)])

/-- Fully split scalar CSR row 148752, above 1167317. -/
theorem row_148752 : ordinaryPi (FullData.A.row (148752 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1167317) := ⟨Elkies28.K28Z043.datum059.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148752 : Fin 149155) 1167317
    Elkies28.K28Z043.datum059.translatedRoot Elkies28.K28Z043.datum060.translatedRoot Elkies28.K28Z043.datum061.translatedRoot
    Elkies28.K28Z043.datum059.exponent Elkies28.K28Z043.datum060.exponent Elkies28.K28Z043.datum061.exponent
    Elkies28.K28Z043.datum059.root Elkies28.K28Z043.datum060.root Elkies28.K28Z043.datum061.root
    90476 90477 90478
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum059 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum059 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum059 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90476, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum060 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum060 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum060 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90477, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum061 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum061 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum061 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90478, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148752) =
      [(90476, 2), (90477, 2), (90478, 2)])

/-- Fully split scalar CSR row 148753, above 1167391. -/
theorem row_148753 : ordinaryPi (FullData.A.row (148753 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1167391) := ⟨Elkies28.K28Z043.datum064.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148753 : Fin 149155) 1167391
    Elkies28.K28Z043.datum064.translatedRoot Elkies28.K28Z043.datum065.translatedRoot Elkies28.K28Z043.datum066.translatedRoot
    Elkies28.K28Z043.datum064.exponent Elkies28.K28Z043.datum065.exponent Elkies28.K28Z043.datum066.exponent
    Elkies28.K28Z043.datum064.root Elkies28.K28Z043.datum065.root Elkies28.K28Z043.datum066.root
    90481 90482 90483
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum064 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum064 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum064 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90481, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum065 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum065 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum065 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90482, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum066 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum066 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum066 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90483, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148753) =
      [(90481, 2), (90482, 2), (90483, 2)])

/-- Fully split scalar CSR row 148754, above 1167667. -/
theorem row_148754 : ordinaryPi (FullData.A.row (148754 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1167667) := ⟨Elkies28.K28Z043.datum077.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148754 : Fin 149155) 1167667
    Elkies28.K28Z043.datum077.translatedRoot Elkies28.K28Z043.datum078.translatedRoot Elkies28.K28Z043.datum079.translatedRoot
    Elkies28.K28Z043.datum077.exponent Elkies28.K28Z043.datum078.exponent Elkies28.K28Z043.datum079.exponent
    Elkies28.K28Z043.datum077.root Elkies28.K28Z043.datum078.root Elkies28.K28Z043.datum079.root
    90494 90495 90496
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum077 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum077 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum077 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90494, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum078 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum078 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum078 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90495, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum079 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum079 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum079 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90496, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148754) =
      [(90494, 2), (90495, 2), (90496, 2)])

/-- Fully split scalar CSR row 148755, above 1167953. -/
theorem row_148755 : ordinaryPi (FullData.A.row (148755 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1167953) := ⟨Elkies28.K28Z043.datum094.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148755 : Fin 149155) 1167953
    Elkies28.K28Z043.datum094.translatedRoot Elkies28.K28Z043.datum095.translatedRoot Elkies28.K28Z043.datum096.translatedRoot
    Elkies28.K28Z043.datum094.exponent Elkies28.K28Z043.datum095.exponent Elkies28.K28Z043.datum096.exponent
    Elkies28.K28Z043.datum094.root Elkies28.K28Z043.datum095.root Elkies28.K28Z043.datum096.root
    90511 90512 90513
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum094 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum094 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum094 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90511, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum095 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum095 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum095 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90512, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum096 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum096 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum096 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90513, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148755) =
      [(90511, 2), (90512, 2), (90513, 2)])

/-- Fully split scalar CSR row 148756, above 1168007. -/
theorem row_148756 : ordinaryPi (FullData.A.row (148756 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1168007) := ⟨Elkies28.K28Z043.datum099.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148756 : Fin 149155) 1168007
    Elkies28.K28Z043.datum099.translatedRoot Elkies28.K28Z043.datum100.translatedRoot Elkies28.K28Z043.datum101.translatedRoot
    Elkies28.K28Z043.datum099.exponent Elkies28.K28Z043.datum100.exponent Elkies28.K28Z043.datum101.exponent
    Elkies28.K28Z043.datum099.root Elkies28.K28Z043.datum100.root Elkies28.K28Z043.datum101.root
    90516 90517 90518
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum099 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum099 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum099 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90516, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum100 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum100 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum100 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90517, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum101 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum101 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum101 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90518, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148756) =
      [(90516, 2), (90517, 2), (90518, 2)])

/-- Fully split scalar CSR row 148757, above 1168133. -/
theorem row_148757 : ordinaryPi (FullData.A.row (148757 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1168133) := ⟨Elkies28.K28Z043.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148757 : Fin 149155) 1168133
    Elkies28.K28Z043.datum103.translatedRoot Elkies28.K28Z043.datum104.translatedRoot Elkies28.K28Z043.datum105.translatedRoot
    Elkies28.K28Z043.datum103.exponent Elkies28.K28Z043.datum104.exponent Elkies28.K28Z043.datum105.exponent
    Elkies28.K28Z043.datum103.root Elkies28.K28Z043.datum104.root Elkies28.K28Z043.datum105.root
    90520 90521 90522
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum103 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum103 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum103 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90520, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum104 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum104 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum104 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90521, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum105 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum105 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum105 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90522, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148757) =
      [(90520, 2), (90521, 2), (90522, 2)])

/-- Fully split scalar CSR row 148758, above 1168169. -/
theorem row_148758 : ordinaryPi (FullData.A.row (148758 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1168169) := ⟨Elkies28.K28Z043.datum106.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148758 : Fin 149155) 1168169
    Elkies28.K28Z043.datum106.translatedRoot Elkies28.K28Z043.datum107.translatedRoot Elkies28.K28Z043.datum108.translatedRoot
    Elkies28.K28Z043.datum106.exponent Elkies28.K28Z043.datum107.exponent Elkies28.K28Z043.datum108.exponent
    Elkies28.K28Z043.datum106.root Elkies28.K28Z043.datum107.root Elkies28.K28Z043.datum108.root
    90523 90524 90525
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum106 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum106 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum106 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90523, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum107 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum107 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum107 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90524, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum108 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum108 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum108 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90525, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148758) =
      [(90523, 2), (90524, 2), (90525, 2)])

/-- Fully split scalar CSR row 148759, above 1168183. -/
theorem row_148759 : ordinaryPi (FullData.A.row (148759 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1168183) := ⟨Elkies28.K28Z043.datum109.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148759 : Fin 149155) 1168183
    Elkies28.K28Z043.datum109.translatedRoot Elkies28.K28Z043.datum110.translatedRoot Elkies28.K28Z043.datum111.translatedRoot
    Elkies28.K28Z043.datum109.exponent Elkies28.K28Z043.datum110.exponent Elkies28.K28Z043.datum111.exponent
    Elkies28.K28Z043.datum109.root Elkies28.K28Z043.datum110.root Elkies28.K28Z043.datum111.root
    90526 90527 90528
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum109 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum109 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum109 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90526, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum110 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum110 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum110 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90527, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum111 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum111 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum111 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90528, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148759) =
      [(90526, 2), (90527, 2), (90528, 2)])

/-- Fully split scalar CSR row 148760, above 1168241. -/
theorem row_148760 : ordinaryPi (FullData.A.row (148760 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1168241) := ⟨Elkies28.K28Z043.datum113.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148760 : Fin 149155) 1168241
    Elkies28.K28Z043.datum113.translatedRoot Elkies28.K28Z043.datum114.translatedRoot Elkies28.K28Z043.datum115.translatedRoot
    Elkies28.K28Z043.datum113.exponent Elkies28.K28Z043.datum114.exponent Elkies28.K28Z043.datum115.exponent
    Elkies28.K28Z043.datum113.root Elkies28.K28Z043.datum114.root Elkies28.K28Z043.datum115.root
    90530 90531 90532
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum113 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum113 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum113 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90530, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum114 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum114 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum114 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90531, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum115 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum115 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum115 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90532, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148760) =
      [(90530, 2), (90531, 2), (90532, 2)])

/-- Fully split scalar CSR row 148761, above 1168247. -/
theorem row_148761 : ordinaryPi (FullData.A.row (148761 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1168247) := ⟨Elkies28.K28Z043.datum117.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148761 : Fin 149155) 1168247
    Elkies28.K28Z043.datum117.translatedRoot Elkies28.K28Z043.datum118.translatedRoot Elkies28.K28Z043.datum119.translatedRoot
    Elkies28.K28Z043.datum117.exponent Elkies28.K28Z043.datum118.exponent Elkies28.K28Z043.datum119.exponent
    Elkies28.K28Z043.datum117.root Elkies28.K28Z043.datum118.root Elkies28.K28Z043.datum119.root
    90534 90535 90536
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum117 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum117 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum117 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90534, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum118 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum118 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum118 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90535, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum119 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum119 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum119 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90536, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148761) =
      [(90534, 2), (90535, 2), (90536, 2)])

/-- Fully split scalar CSR row 148762, above 1168361. -/
theorem row_148762 : ordinaryPi (FullData.A.row (148762 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1168361) := ⟨Elkies28.K28Z043.datum123.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148762 : Fin 149155) 1168361
    Elkies28.K28Z043.datum123.translatedRoot Elkies28.K28Z043.datum124.translatedRoot Elkies28.K28Z043.datum125.translatedRoot
    Elkies28.K28Z043.datum123.exponent Elkies28.K28Z043.datum124.exponent Elkies28.K28Z043.datum125.exponent
    Elkies28.K28Z043.datum123.root Elkies28.K28Z043.datum124.root Elkies28.K28Z043.datum125.root
    90540 90541 90542
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum123 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum123 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum123 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90540, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum124 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum124 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum124 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90541, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum125 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum125 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum125 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90542, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148762) =
      [(90540, 2), (90541, 2), (90542, 2)])

/-- Fully split scalar CSR row 148763, above 1168403. -/
theorem row_148763 : ordinaryPi (FullData.A.row (148763 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1168403) := ⟨Elkies28.K28Z043.datum126.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148763 : Fin 149155) 1168403
    Elkies28.K28Z043.datum126.translatedRoot Elkies28.K28Z043.datum127.translatedRoot Elkies28.K28Z043.datum128.translatedRoot
    Elkies28.K28Z043.datum126.exponent Elkies28.K28Z043.datum127.exponent Elkies28.K28Z043.datum128.exponent
    Elkies28.K28Z043.datum126.root Elkies28.K28Z043.datum127.root Elkies28.K28Z043.datum128.root
    90543 90544 90545
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum126 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum126 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum126 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90543, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum127 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum127 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum127 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90544, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum128 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum128 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum128 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90545, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148763) =
      [(90543, 2), (90544, 2), (90545, 2)])

/-- Fully split scalar CSR row 148764, above 1168451. -/
theorem row_148764 : ordinaryPi (FullData.A.row (148764 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1168451) := ⟨Elkies28.K28Z043.datum130.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148764 : Fin 149155) 1168451
    Elkies28.K28Z043.datum130.translatedRoot Elkies28.K28Z043.datum131.translatedRoot Elkies28.K28Z043.datum132.translatedRoot
    Elkies28.K28Z043.datum130.exponent Elkies28.K28Z043.datum131.exponent Elkies28.K28Z043.datum132.exponent
    Elkies28.K28Z043.datum130.root Elkies28.K28Z043.datum131.root Elkies28.K28Z043.datum132.root
    90547 90548 90549
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum130 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum130 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum130 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90547, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum131 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum131 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum131 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90548, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum132 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum132 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum132 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90549, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148764) =
      [(90547, 2), (90548, 2), (90549, 2)])

/-- Fully split scalar CSR row 148765, above 1168537. -/
theorem row_148765 : ordinaryPi (FullData.A.row (148765 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1168537) := ⟨Elkies28.K28Z043.datum137.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148765 : Fin 149155) 1168537
    Elkies28.K28Z043.datum137.translatedRoot Elkies28.K28Z043.datum138.translatedRoot Elkies28.K28Z043.datum139.translatedRoot
    Elkies28.K28Z043.datum137.exponent Elkies28.K28Z043.datum138.exponent Elkies28.K28Z043.datum139.exponent
    Elkies28.K28Z043.datum137.root Elkies28.K28Z043.datum138.root Elkies28.K28Z043.datum139.root
    90554 90555 90556
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum137 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum137 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum137 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90554, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum138 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum138 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum138 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90555, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum139 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum139 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum139 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90556, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148765) =
      [(90554, 2), (90555, 2), (90556, 2)])

/-- Fully split scalar CSR row 148766, above 1168831. -/
theorem row_148766 : ordinaryPi (FullData.A.row (148766 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1168831) := ⟨Elkies28.K28Z043.datum146.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148766 : Fin 149155) 1168831
    Elkies28.K28Z043.datum146.translatedRoot Elkies28.K28Z043.datum147.translatedRoot Elkies28.K28Z043.datum148.translatedRoot
    Elkies28.K28Z043.datum146.exponent Elkies28.K28Z043.datum147.exponent Elkies28.K28Z043.datum148.exponent
    Elkies28.K28Z043.datum146.root Elkies28.K28Z043.datum147.root Elkies28.K28Z043.datum148.root
    90563 90564 90565
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum146 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum146 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum146 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90563, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum147 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum147 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum147 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90564, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum148 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum148 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum148 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90565, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148766) =
      [(90563, 2), (90564, 2), (90565, 2)])

/-- Fully split scalar CSR row 148767, above 1168969. -/
theorem row_148767 : ordinaryPi (FullData.A.row (148767 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1168969) := ⟨Elkies28.K28Z043.datum157.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148767 : Fin 149155) 1168969
    Elkies28.K28Z043.datum157.translatedRoot Elkies28.K28Z043.datum158.translatedRoot Elkies28.K28Z043.datum159.translatedRoot
    Elkies28.K28Z043.datum157.exponent Elkies28.K28Z043.datum158.exponent Elkies28.K28Z043.datum159.exponent
    Elkies28.K28Z043.datum157.root Elkies28.K28Z043.datum158.root Elkies28.K28Z043.datum159.root
    90574 90575 90576
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum157 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum157 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum157 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90574, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum158 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum158 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum158 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90575, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum159 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum159 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum159 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90576, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148767) =
      [(90574, 2), (90575, 2), (90576, 2)])

/-- Fully split scalar CSR row 148768, above 1168997. -/
theorem row_148768 : ordinaryPi (FullData.A.row (148768 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1168997) := ⟨Elkies28.K28Z043.datum161.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148768 : Fin 149155) 1168997
    Elkies28.K28Z043.datum161.translatedRoot Elkies28.K28Z043.datum162.translatedRoot Elkies28.K28Z043.datum163.translatedRoot
    Elkies28.K28Z043.datum161.exponent Elkies28.K28Z043.datum162.exponent Elkies28.K28Z043.datum163.exponent
    Elkies28.K28Z043.datum161.root Elkies28.K28Z043.datum162.root Elkies28.K28Z043.datum163.root
    90578 90579 90580
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum161 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum161 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum161 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90578, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum162 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum162 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum162 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90579, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum163 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum163 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum163 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90580, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148768) =
      [(90578, 2), (90579, 2), (90580, 2)])

/-- Fully split scalar CSR row 148769, above 1169011. -/
theorem row_148769 : ordinaryPi (FullData.A.row (148769 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1169011) := ⟨Elkies28.K28Z043.datum164.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148769 : Fin 149155) 1169011
    Elkies28.K28Z043.datum164.translatedRoot Elkies28.K28Z043.datum165.translatedRoot Elkies28.K28Z043.datum166.translatedRoot
    Elkies28.K28Z043.datum164.exponent Elkies28.K28Z043.datum165.exponent Elkies28.K28Z043.datum166.exponent
    Elkies28.K28Z043.datum164.root Elkies28.K28Z043.datum165.root Elkies28.K28Z043.datum166.root
    90581 90582 90583
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum164 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum164 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum164 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90581, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum165 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum165 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum165 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90582, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum166 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum166 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum166 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90583, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148769) =
      [(90581, 2), (90582, 2), (90583, 2)])

/-- Fully split scalar CSR row 148770, above 1169191. -/
theorem row_148770 : ordinaryPi (FullData.A.row (148770 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1169191) := ⟨Elkies28.K28Z043.datum174.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148770 : Fin 149155) 1169191
    Elkies28.K28Z043.datum174.translatedRoot Elkies28.K28Z043.datum175.translatedRoot Elkies28.K28Z043.datum176.translatedRoot
    Elkies28.K28Z043.datum174.exponent Elkies28.K28Z043.datum175.exponent Elkies28.K28Z043.datum176.exponent
    Elkies28.K28Z043.datum174.root Elkies28.K28Z043.datum175.root Elkies28.K28Z043.datum176.root
    90591 90592 90593
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum174 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum174 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum174 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90591, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum175 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum175 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum175 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90592, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum176 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum176 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum176 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90593, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148770) =
      [(90591, 2), (90592, 2), (90593, 2)])

/-- Fully split scalar CSR row 148771, above 1169353. -/
theorem row_148771 : ordinaryPi (FullData.A.row (148771 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1169353) := ⟨Elkies28.K28Z043.datum182.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148771 : Fin 149155) 1169353
    Elkies28.K28Z043.datum182.translatedRoot Elkies28.K28Z043.datum183.translatedRoot Elkies28.K28Z043.datum184.translatedRoot
    Elkies28.K28Z043.datum182.exponent Elkies28.K28Z043.datum183.exponent Elkies28.K28Z043.datum184.exponent
    Elkies28.K28Z043.datum182.root Elkies28.K28Z043.datum183.root Elkies28.K28Z043.datum184.root
    90599 90600 90601
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum182 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum182 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum182 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90599, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum183 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum183 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum183 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90600, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum184 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum184 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum184 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90601, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148771) =
      [(90599, 2), (90600, 2), (90601, 2)])

/-- Fully split scalar CSR row 148772, above 1169473. -/
theorem row_148772 : ordinaryPi (FullData.A.row (148772 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1169473) := ⟨Elkies28.K28Z043.datum190.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148772 : Fin 149155) 1169473
    Elkies28.K28Z043.datum190.translatedRoot Elkies28.K28Z043.datum191.translatedRoot Elkies28.K28Z043.datum192.translatedRoot
    Elkies28.K28Z043.datum190.exponent Elkies28.K28Z043.datum191.exponent Elkies28.K28Z043.datum192.exponent
    Elkies28.K28Z043.datum190.root Elkies28.K28Z043.datum191.root Elkies28.K28Z043.datum192.root
    90607 90608 90609
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum190 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum190 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum190 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90607, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum191 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum191 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum191 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90608, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum192 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum192 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum192 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90609, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148772) =
      [(90607, 2), (90608, 2), (90609, 2)])

/-- Fully split scalar CSR row 148773, above 1169521. -/
theorem row_148773 : ordinaryPi (FullData.A.row (148773 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1169521) := ⟨Elkies28.K28Z043.datum194.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148773 : Fin 149155) 1169521
    Elkies28.K28Z043.datum194.translatedRoot Elkies28.K28Z043.datum195.translatedRoot Elkies28.K28Z043.datum196.translatedRoot
    Elkies28.K28Z043.datum194.exponent Elkies28.K28Z043.datum195.exponent Elkies28.K28Z043.datum196.exponent
    Elkies28.K28Z043.datum194.root Elkies28.K28Z043.datum195.root Elkies28.K28Z043.datum196.root
    90611 90612 90613
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum194 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum194 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum194 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90611, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum195 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum195 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum195 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90612, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum196 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum196 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum196 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90613, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148773) =
      [(90611, 2), (90612, 2), (90613, 2)])

/-- Fully split scalar CSR row 148774, above 1170193. -/
theorem row_148774 : ordinaryPi (FullData.A.row (148774 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1170193) := ⟨Elkies28.K28Z043.datum224.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148774 : Fin 149155) 1170193
    Elkies28.K28Z043.datum224.translatedRoot Elkies28.K28Z043.datum225.translatedRoot Elkies28.K28Z043.datum226.translatedRoot
    Elkies28.K28Z043.datum224.exponent Elkies28.K28Z043.datum225.exponent Elkies28.K28Z043.datum226.exponent
    Elkies28.K28Z043.datum224.root Elkies28.K28Z043.datum225.root Elkies28.K28Z043.datum226.root
    90641 90642 90643
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum224 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum224 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum224 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90641, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum225 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum225 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum225 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90642, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum226 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum226 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum226 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90643, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148774) =
      [(90641, 2), (90642, 2), (90643, 2)])

/-- Fully split scalar CSR row 148775, above 1170209. -/
theorem row_148775 : ordinaryPi (FullData.A.row (148775 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1170209) := ⟨Elkies28.K28Z043.datum228.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148775 : Fin 149155) 1170209
    Elkies28.K28Z043.datum228.translatedRoot Elkies28.K28Z043.datum229.translatedRoot Elkies28.K28Z043.datum230.translatedRoot
    Elkies28.K28Z043.datum228.exponent Elkies28.K28Z043.datum229.exponent Elkies28.K28Z043.datum230.exponent
    Elkies28.K28Z043.datum228.root Elkies28.K28Z043.datum229.root Elkies28.K28Z043.datum230.root
    90645 90646 90647
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum228 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum228 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum228 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90645, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum229 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum229 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum229 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90646, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum230 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum230 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum230 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90647, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148775) =
      [(90645, 2), (90646, 2), (90647, 2)])

/-- Fully split scalar CSR row 148776, above 1170251. -/
theorem row_148776 : ordinaryPi (FullData.A.row (148776 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1170251) := ⟨Elkies28.K28Z043.datum231.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148776 : Fin 149155) 1170251
    Elkies28.K28Z043.datum231.translatedRoot Elkies28.K28Z043.datum232.translatedRoot Elkies28.K28Z043.datum233.translatedRoot
    Elkies28.K28Z043.datum231.exponent Elkies28.K28Z043.datum232.exponent Elkies28.K28Z043.datum233.exponent
    Elkies28.K28Z043.datum231.root Elkies28.K28Z043.datum232.root Elkies28.K28Z043.datum233.root
    90648 90649 90650
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum231 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum231 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum231 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90648, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum232 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum232 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum232 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90649, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum233 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum233 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum233 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90650, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148776) =
      [(90648, 2), (90649, 2), (90650, 2)])

/-- Fully split scalar CSR row 148777, above 1170317. -/
theorem row_148777 : ordinaryPi (FullData.A.row (148777 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1170317) := ⟨Elkies28.K28Z043.datum237.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148777 : Fin 149155) 1170317
    Elkies28.K28Z043.datum237.translatedRoot Elkies28.K28Z043.datum238.translatedRoot Elkies28.K28Z043.datum239.translatedRoot
    Elkies28.K28Z043.datum237.exponent Elkies28.K28Z043.datum238.exponent Elkies28.K28Z043.datum239.exponent
    Elkies28.K28Z043.datum237.root Elkies28.K28Z043.datum238.root Elkies28.K28Z043.datum239.root
    90654 90655 90656
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum237 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum237 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum237 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90654, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum238 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum238 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum238 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90655, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum239 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum239 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum239 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90656, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148777) =
      [(90654, 2), (90655, 2), (90656, 2)])

/-- Fully split scalar CSR row 148778, above 1170443. -/
theorem row_148778 : ordinaryPi (FullData.A.row (148778 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1170443) := ⟨Elkies28.K28Z043.datum242.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148778 : Fin 149155) 1170443
    Elkies28.K28Z043.datum242.translatedRoot Elkies28.K28Z043.datum243.translatedRoot Elkies28.K28Z043.datum244.translatedRoot
    Elkies28.K28Z043.datum242.exponent Elkies28.K28Z043.datum243.exponent Elkies28.K28Z043.datum244.exponent
    Elkies28.K28Z043.datum242.root Elkies28.K28Z043.datum243.root Elkies28.K28Z043.datum244.root
    90659 90660 90661
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum242 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum242 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum242 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90659, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum243 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum243 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum243 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90660, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum244 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum244 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum244 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90661, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148778) =
      [(90659, 2), (90660, 2), (90661, 2)])

/-- Fully split scalar CSR row 148779, above 1170461. -/
theorem row_148779 : ordinaryPi (FullData.A.row (148779 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1170461) := ⟨Elkies28.K28Z043.datum246.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148779 : Fin 149155) 1170461
    Elkies28.K28Z043.datum246.translatedRoot Elkies28.K28Z043.datum247.translatedRoot Elkies28.K28Z043.datum248.translatedRoot
    Elkies28.K28Z043.datum246.exponent Elkies28.K28Z043.datum247.exponent Elkies28.K28Z043.datum248.exponent
    Elkies28.K28Z043.datum246.root Elkies28.K28Z043.datum247.root Elkies28.K28Z043.datum248.root
    90663 90664 90665
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum246 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum246 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum246 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90663, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum247 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum247 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum247 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90664, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum248 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum248 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum248 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90665, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148779) =
      [(90663, 2), (90664, 2), (90665, 2)])

/-- Fully split scalar CSR row 148780, above 1170517. -/
theorem row_148780 : ordinaryPi (FullData.A.row (148780 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1170517) := ⟨Elkies28.K28Z043.datum250.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148780 : Fin 149155) 1170517
    Elkies28.K28Z043.datum250.translatedRoot Elkies28.K28Z043.datum251.translatedRoot Elkies28.K28Z043.datum252.translatedRoot
    Elkies28.K28Z043.datum250.exponent Elkies28.K28Z043.datum251.exponent Elkies28.K28Z043.datum252.exponent
    Elkies28.K28Z043.datum250.root Elkies28.K28Z043.datum251.root Elkies28.K28Z043.datum252.root
    90667 90668 90669
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum250 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum250 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum250 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90667, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum251 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum251 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum251 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90668, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum252 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum252 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum252 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90669, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148780) =
      [(90667, 2), (90668, 2), (90669, 2)])

/-- Fully split scalar CSR row 148781, above 1170593. -/
theorem row_148781 : ordinaryPi (FullData.A.row (148781 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1170593) := ⟨Elkies28.K28Z043.datum255.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148781 : Fin 149155) 1170593
    Elkies28.K28Z043.datum255.translatedRoot Elkies28.K28Z043.datum256.translatedRoot Elkies28.K28Z043.datum257.translatedRoot
    Elkies28.K28Z043.datum255.exponent Elkies28.K28Z043.datum256.exponent Elkies28.K28Z043.datum257.exponent
    Elkies28.K28Z043.datum255.root Elkies28.K28Z043.datum256.root Elkies28.K28Z043.datum257.root
    90672 90673 90674
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum255 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum255 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum255 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90672, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum256 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum256 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum256 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90673, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum257 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum257 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum257 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90674, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148781) =
      [(90672, 2), (90673, 2), (90674, 2)])

/-- Fully split scalar CSR row 148782, above 1170649. -/
theorem row_148782 : ordinaryPi (FullData.A.row (148782 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1170649) := ⟨Elkies28.K28Z043.datum261.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148782 : Fin 149155) 1170649
    Elkies28.K28Z043.datum261.translatedRoot Elkies28.K28Z043.datum262.translatedRoot Elkies28.K28Z043.datum263.translatedRoot
    Elkies28.K28Z043.datum261.exponent Elkies28.K28Z043.datum262.exponent Elkies28.K28Z043.datum263.exponent
    Elkies28.K28Z043.datum261.root Elkies28.K28Z043.datum262.root Elkies28.K28Z043.datum263.root
    90678 90679 90680
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum261 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum261 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum261 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90678, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum262 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum262 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum262 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90679, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum263 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum263 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum263 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90680, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148782) =
      [(90678, 2), (90679, 2), (90680, 2)])

/-- Fully split scalar CSR row 148783, above 1170941. -/
theorem row_148783 : ordinaryPi (FullData.A.row (148783 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1170941) := ⟨Elkies28.K28Z043.datum277.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148783 : Fin 149155) 1170941
    Elkies28.K28Z043.datum277.translatedRoot Elkies28.K28Z043.datum278.translatedRoot Elkies28.K28Z043.datum279.translatedRoot
    Elkies28.K28Z043.datum277.exponent Elkies28.K28Z043.datum278.exponent Elkies28.K28Z043.datum279.exponent
    Elkies28.K28Z043.datum277.root Elkies28.K28Z043.datum278.root Elkies28.K28Z043.datum279.root
    90694 90695 90696
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum277 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum277 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum277 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90694, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum278 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum278 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum278 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90695, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum279 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum279 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum279 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90696, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148783) =
      [(90694, 2), (90695, 2), (90696, 2)])

/-- Fully split scalar CSR row 148784, above 1171031. -/
theorem row_148784 : ordinaryPi (FullData.A.row (148784 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1171031) := ⟨Elkies28.K28Z043.datum283.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148784 : Fin 149155) 1171031
    Elkies28.K28Z043.datum283.translatedRoot Elkies28.K28Z043.datum284.translatedRoot Elkies28.K28Z043.datum285.translatedRoot
    Elkies28.K28Z043.datum283.exponent Elkies28.K28Z043.datum284.exponent Elkies28.K28Z043.datum285.exponent
    Elkies28.K28Z043.datum283.root Elkies28.K28Z043.datum284.root Elkies28.K28Z043.datum285.root
    90700 90701 90702
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum283 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum283 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum283 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90700, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum284 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum284 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum284 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90701, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum285 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum285 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum285 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90702, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148784) =
      [(90700, 2), (90701, 2), (90702, 2)])

/-- Fully split scalar CSR row 148785, above 1171117. -/
theorem row_148785 : ordinaryPi (FullData.A.row (148785 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1171117) := ⟨Elkies28.K28Z043.datum292.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148785 : Fin 149155) 1171117
    Elkies28.K28Z043.datum292.translatedRoot Elkies28.K28Z043.datum293.translatedRoot Elkies28.K28Z043.datum294.translatedRoot
    Elkies28.K28Z043.datum292.exponent Elkies28.K28Z043.datum293.exponent Elkies28.K28Z043.datum294.exponent
    Elkies28.K28Z043.datum292.root Elkies28.K28Z043.datum293.root Elkies28.K28Z043.datum294.root
    90709 90710 90711
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum292 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum292 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum292 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90709, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum293 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum293 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum293 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90710, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum294 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum294 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum294 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90711, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148785) =
      [(90709, 2), (90710, 2), (90711, 2)])

/-- Fully split scalar CSR row 148786, above 1171529. -/
theorem row_148786 : ordinaryPi (FullData.A.row (148786 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1171529) := ⟨Elkies28.K28Z043.datum311.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148786 : Fin 149155) 1171529
    Elkies28.K28Z043.datum311.translatedRoot Elkies28.K28Z043.datum312.translatedRoot Elkies28.K28Z043.datum313.translatedRoot
    Elkies28.K28Z043.datum311.exponent Elkies28.K28Z043.datum312.exponent Elkies28.K28Z043.datum313.exponent
    Elkies28.K28Z043.datum311.root Elkies28.K28Z043.datum312.root Elkies28.K28Z043.datum313.root
    90728 90729 90730
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum311 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum311 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum311 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90728, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum312 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum312 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum312 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90729, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum313 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum313 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum313 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90730, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148786) =
      [(90728, 2), (90729, 2), (90730, 2)])

/-- Fully split scalar CSR row 148787, above 1171747. -/
theorem row_148787 : ordinaryPi (FullData.A.row (148787 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1171747) := ⟨Elkies28.K28Z043.datum322.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148787 : Fin 149155) 1171747
    Elkies28.K28Z043.datum322.translatedRoot Elkies28.K28Z043.datum323.translatedRoot Elkies28.K28Z043.datum324.translatedRoot
    Elkies28.K28Z043.datum322.exponent Elkies28.K28Z043.datum323.exponent Elkies28.K28Z043.datum324.exponent
    Elkies28.K28Z043.datum322.root Elkies28.K28Z043.datum323.root Elkies28.K28Z043.datum324.root
    90739 90740 90741
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum322 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum322 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum322 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90739, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum323 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum323 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum323 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90740, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum324 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum324 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum324 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90741, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148787) =
      [(90739, 2), (90740, 2), (90741, 2)])

/-- Fully split scalar CSR row 148788, above 1171823. -/
theorem row_148788 : ordinaryPi (FullData.A.row (148788 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1171823) := ⟨Elkies28.K28Z043.datum329.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148788 : Fin 149155) 1171823
    Elkies28.K28Z043.datum329.translatedRoot Elkies28.K28Z043.datum330.translatedRoot Elkies28.K28Z043.datum331.translatedRoot
    Elkies28.K28Z043.datum329.exponent Elkies28.K28Z043.datum330.exponent Elkies28.K28Z043.datum331.exponent
    Elkies28.K28Z043.datum329.root Elkies28.K28Z043.datum330.root Elkies28.K28Z043.datum331.root
    90746 90747 90748
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum329 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum329 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum329 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90746, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum330 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum330 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum330 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90747, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum331 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum331 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum331 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90748, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148788) =
      [(90746, 2), (90747, 2), (90748, 2)])

/-- Fully split scalar CSR row 148789, above 1171921. -/
theorem row_148789 : ordinaryPi (FullData.A.row (148789 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1171921) := ⟨Elkies28.K28Z043.datum334.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148789 : Fin 149155) 1171921
    Elkies28.K28Z043.datum334.translatedRoot Elkies28.K28Z043.datum335.translatedRoot Elkies28.K28Z043.datum336.translatedRoot
    Elkies28.K28Z043.datum334.exponent Elkies28.K28Z043.datum335.exponent Elkies28.K28Z043.datum336.exponent
    Elkies28.K28Z043.datum334.root Elkies28.K28Z043.datum335.root Elkies28.K28Z043.datum336.root
    90751 90752 90753
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum334 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum334 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum334 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90751, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum335 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum335 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum335 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90752, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum336 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum336 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum336 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90753, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148789) =
      [(90751, 2), (90752, 2), (90753, 2)])

/-- Fully split scalar CSR row 148790, above 1171999. -/
theorem row_148790 : ordinaryPi (FullData.A.row (148790 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1171999) := ⟨Elkies28.K28Z043.datum342.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148790 : Fin 149155) 1171999
    Elkies28.K28Z043.datum342.translatedRoot Elkies28.K28Z043.datum343.translatedRoot Elkies28.K28Z043.datum344.translatedRoot
    Elkies28.K28Z043.datum342.exponent Elkies28.K28Z043.datum343.exponent Elkies28.K28Z043.datum344.exponent
    Elkies28.K28Z043.datum342.root Elkies28.K28Z043.datum343.root Elkies28.K28Z043.datum344.root
    90759 90760 90761
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum342 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum342 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum342 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90759, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum343 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum343 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum343 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90760, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum344 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum344 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum344 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90761, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148790) =
      [(90759, 2), (90760, 2), (90761, 2)])

/-- Fully split scalar CSR row 148791, above 1172111. -/
theorem row_148791 : ordinaryPi (FullData.A.row (148791 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1172111) := ⟨Elkies28.K28Z043.datum350.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148791 : Fin 149155) 1172111
    Elkies28.K28Z043.datum350.translatedRoot Elkies28.K28Z043.datum351.translatedRoot Elkies28.K28Z043.datum352.translatedRoot
    Elkies28.K28Z043.datum350.exponent Elkies28.K28Z043.datum351.exponent Elkies28.K28Z043.datum352.exponent
    Elkies28.K28Z043.datum350.root Elkies28.K28Z043.datum351.root Elkies28.K28Z043.datum352.root
    90767 90768 90769
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum350 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum350 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum350 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90767, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum351 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum351 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum351 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90768, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum352 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum352 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum352 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90769, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148791) =
      [(90767, 2), (90768, 2), (90769, 2)])

/-- Fully split scalar CSR row 148792, above 1172233. -/
theorem row_148792 : ordinaryPi (FullData.A.row (148792 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1172233) := ⟨Elkies28.K28Z043.datum356.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148792 : Fin 149155) 1172233
    Elkies28.K28Z043.datum356.translatedRoot Elkies28.K28Z043.datum357.translatedRoot Elkies28.K28Z043.datum358.translatedRoot
    Elkies28.K28Z043.datum356.exponent Elkies28.K28Z043.datum357.exponent Elkies28.K28Z043.datum358.exponent
    Elkies28.K28Z043.datum356.root Elkies28.K28Z043.datum357.root Elkies28.K28Z043.datum358.root
    90773 90774 90775
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum356 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum356 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum356 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90773, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum357 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum357 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum357 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90774, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum358 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum358 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum358 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90775, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148792) =
      [(90773, 2), (90774, 2), (90775, 2)])

/-- Fully split scalar CSR row 148793, above 1172443. -/
theorem row_148793 : ordinaryPi (FullData.A.row (148793 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1172443) := ⟨Elkies28.K28Z043.datum368.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148793 : Fin 149155) 1172443
    Elkies28.K28Z043.datum368.translatedRoot Elkies28.K28Z043.datum369.translatedRoot Elkies28.K28Z043.datum370.translatedRoot
    Elkies28.K28Z043.datum368.exponent Elkies28.K28Z043.datum369.exponent Elkies28.K28Z043.datum370.exponent
    Elkies28.K28Z043.datum368.root Elkies28.K28Z043.datum369.root Elkies28.K28Z043.datum370.root
    90785 90786 90787
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum368 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum368 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum368 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90785, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum369 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum369 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum369 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90786, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum370 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum370 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum370 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90787, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148793) =
      [(90785, 2), (90786, 2), (90787, 2)])

/-- Fully split scalar CSR row 148794, above 1172531. -/
theorem row_148794 : ordinaryPi (FullData.A.row (148794 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1172531) := ⟨Elkies28.K28Z043.datum374.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148794 : Fin 149155) 1172531
    Elkies28.K28Z043.datum374.translatedRoot Elkies28.K28Z043.datum375.translatedRoot Elkies28.K28Z043.datum376.translatedRoot
    Elkies28.K28Z043.datum374.exponent Elkies28.K28Z043.datum375.exponent Elkies28.K28Z043.datum376.exponent
    Elkies28.K28Z043.datum374.root Elkies28.K28Z043.datum375.root Elkies28.K28Z043.datum376.root
    90791 90792 90793
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum374 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum374 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum374 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90791, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum375 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum375 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum375 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90792, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum376 ∈ Elkies28.K28C453.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum376 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum376 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90793, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148794) =
      [(90791, 2), (90792, 2), (90793, 2)])

/-- Fully split scalar CSR row 148795, above 1172867. -/
theorem row_148795 : ordinaryPi (FullData.A.row (148795 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1172867) := ⟨Elkies28.K28Z043.datum387.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148795 : Fin 149155) 1172867
    Elkies28.K28Z043.datum387.translatedRoot Elkies28.K28Z043.datum388.translatedRoot Elkies28.K28Z043.datum389.translatedRoot
    Elkies28.K28Z043.datum387.exponent Elkies28.K28Z043.datum388.exponent Elkies28.K28Z043.datum389.exponent
    Elkies28.K28Z043.datum387.root Elkies28.K28Z043.datum388.root Elkies28.K28Z043.datum389.root
    90804 90805 90806
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum387 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum387 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum387 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90804, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum388 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum388 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum388 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90805, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum389 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum389 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum389 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90806, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148795) =
      [(90804, 2), (90805, 2), (90806, 2)])

/-- Fully split scalar CSR row 148796, above 1172921. -/
theorem row_148796 : ordinaryPi (FullData.A.row (148796 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1172921) := ⟨Elkies28.K28Z043.datum392.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148796 : Fin 149155) 1172921
    Elkies28.K28Z043.datum392.translatedRoot Elkies28.K28Z043.datum393.translatedRoot Elkies28.K28Z043.datum394.translatedRoot
    Elkies28.K28Z043.datum392.exponent Elkies28.K28Z043.datum393.exponent Elkies28.K28Z043.datum394.exponent
    Elkies28.K28Z043.datum392.root Elkies28.K28Z043.datum393.root Elkies28.K28Z043.datum394.root
    90809 90810 90811
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum392 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum392 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum392 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90809, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum393 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum393 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum393 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90810, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum394 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum394 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum394 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90811, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148796) =
      [(90809, 2), (90810, 2), (90811, 2)])

/-- Fully split scalar CSR row 148797, above 1172939. -/
theorem row_148797 : ordinaryPi (FullData.A.row (148797 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1172939) := ⟨Elkies28.K28Z043.datum396.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148797 : Fin 149155) 1172939
    Elkies28.K28Z043.datum396.translatedRoot Elkies28.K28Z043.datum397.translatedRoot Elkies28.K28Z043.datum398.translatedRoot
    Elkies28.K28Z043.datum396.exponent Elkies28.K28Z043.datum397.exponent Elkies28.K28Z043.datum398.exponent
    Elkies28.K28Z043.datum396.root Elkies28.K28Z043.datum397.root Elkies28.K28Z043.datum398.root
    90813 90814 90815
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum396 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum396 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum396 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90813, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum397 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum397 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum397 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90814, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum398 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum398 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum398 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90815, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148797) =
      [(90813, 2), (90814, 2), (90815, 2)])

/-- Fully split scalar CSR row 148798, above 1173001. -/
theorem row_148798 : ordinaryPi (FullData.A.row (148798 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1173001) := ⟨Elkies28.K28Z043.datum402.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148798 : Fin 149155) 1173001
    Elkies28.K28Z043.datum402.translatedRoot Elkies28.K28Z043.datum403.translatedRoot Elkies28.K28Z043.datum404.translatedRoot
    Elkies28.K28Z043.datum402.exponent Elkies28.K28Z043.datum403.exponent Elkies28.K28Z043.datum404.exponent
    Elkies28.K28Z043.datum402.root Elkies28.K28Z043.datum403.root Elkies28.K28Z043.datum404.root
    90819 90820 90821
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum402 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum402 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum402 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum402 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum402 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90819, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum403 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum403 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum403 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum403 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum403 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90820, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum404 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum404 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum404 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum404 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum404 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90821, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148798) =
      [(90819, 2), (90820, 2), (90821, 2)])

/-- Fully split scalar CSR row 148799, above 1173101. -/
theorem row_148799 : ordinaryPi (FullData.A.row (148799 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1173101) := ⟨Elkies28.K28Z043.datum407.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148799 : Fin 149155) 1173101
    Elkies28.K28Z043.datum407.translatedRoot Elkies28.K28Z043.datum408.translatedRoot Elkies28.K28Z043.datum409.translatedRoot
    Elkies28.K28Z043.datum407.exponent Elkies28.K28Z043.datum408.exponent Elkies28.K28Z043.datum409.exponent
    Elkies28.K28Z043.datum407.root Elkies28.K28Z043.datum408.root Elkies28.K28Z043.datum409.root
    90824 90825 90826
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum407 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum407 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum407 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum407 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum407 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90824, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum408 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum408 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum408 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum408 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum408 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90825, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum409 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum409 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum409 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum409 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum409 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90826, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148799) =
      [(90824, 2), (90825, 2), (90826, 2)])

/-- Fully split scalar CSR row 148800, above 1173121. -/
theorem row_148800 : ordinaryPi (FullData.A.row (148800 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1173121) := ⟨Elkies28.K28Z043.datum410.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148800 : Fin 149155) 1173121
    Elkies28.K28Z043.datum410.translatedRoot Elkies28.K28Z043.datum411.translatedRoot Elkies28.K28Z043.datum412.translatedRoot
    Elkies28.K28Z043.datum410.exponent Elkies28.K28Z043.datum411.exponent Elkies28.K28Z043.datum412.exponent
    Elkies28.K28Z043.datum410.root Elkies28.K28Z043.datum411.root Elkies28.K28Z043.datum412.root
    90827 90828 90829
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum410 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum410 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum410 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum410 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum410 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90827, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum411 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum411 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum411 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum411 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum411 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90828, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum412 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum412 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum412 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum412 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum412 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90829, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148800) =
      [(90827, 2), (90828, 2), (90829, 2)])

/-- Fully split scalar CSR row 148801, above 1173259. -/
theorem row_148801 : ordinaryPi (FullData.A.row (148801 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1173259) := ⟨Elkies28.K28Z043.datum420.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148801 : Fin 149155) 1173259
    Elkies28.K28Z043.datum420.translatedRoot Elkies28.K28Z043.datum421.translatedRoot Elkies28.K28Z043.datum422.translatedRoot
    Elkies28.K28Z043.datum420.exponent Elkies28.K28Z043.datum421.exponent Elkies28.K28Z043.datum422.exponent
    Elkies28.K28Z043.datum420.root Elkies28.K28Z043.datum421.root Elkies28.K28Z043.datum422.root
    90837 90838 90839
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum420 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum420 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum420 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum420 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum420 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90837, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum421 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum421 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum421 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum421 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum421 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90838, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum422 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum422 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum422 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum422 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum422 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90839, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148801) =
      [(90837, 2), (90838, 2), (90839, 2)])

/-- Fully split scalar CSR row 148802, above 1173343. -/
theorem row_148802 : ordinaryPi (FullData.A.row (148802 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1173343) := ⟨Elkies28.K28Z043.datum424.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148802 : Fin 149155) 1173343
    Elkies28.K28Z043.datum424.translatedRoot Elkies28.K28Z043.datum425.translatedRoot Elkies28.K28Z043.datum426.translatedRoot
    Elkies28.K28Z043.datum424.exponent Elkies28.K28Z043.datum425.exponent Elkies28.K28Z043.datum426.exponent
    Elkies28.K28Z043.datum424.root Elkies28.K28Z043.datum425.root Elkies28.K28Z043.datum426.root
    90841 90842 90843
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum424 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum424 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum424 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum424 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum424 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90841, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum425 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum425 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum425 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum425 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum425 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90842, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum426 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum426 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum426 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum426 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum426 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90843, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148802) =
      [(90841, 2), (90842, 2), (90843, 2)])

/-- Fully split scalar CSR row 148803, above 1173407. -/
theorem row_148803 : ordinaryPi (FullData.A.row (148803 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1173407) := ⟨Elkies28.K28Z043.datum431.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148803 : Fin 149155) 1173407
    Elkies28.K28Z043.datum431.translatedRoot Elkies28.K28Z043.datum432.translatedRoot Elkies28.K28Z043.datum433.translatedRoot
    Elkies28.K28Z043.datum431.exponent Elkies28.K28Z043.datum432.exponent Elkies28.K28Z043.datum433.exponent
    Elkies28.K28Z043.datum431.root Elkies28.K28Z043.datum432.root Elkies28.K28Z043.datum433.root
    90848 90849 90850
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum431 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum431 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum431 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum431 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum431 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90848, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum432 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum432 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum432 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum432 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum432 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum433 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum433 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum433 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum433 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum433 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90850, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148803) =
      [(90848, 2), (90849, 2), (90850, 2)])

/-- Fully split scalar CSR row 148804, above 1173433. -/
theorem row_148804 : ordinaryPi (FullData.A.row (148804 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1173433) := ⟨Elkies28.K28Z043.datum434.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148804 : Fin 149155) 1173433
    Elkies28.K28Z043.datum434.translatedRoot Elkies28.K28Z043.datum435.translatedRoot Elkies28.K28Z043.datum436.translatedRoot
    Elkies28.K28Z043.datum434.exponent Elkies28.K28Z043.datum435.exponent Elkies28.K28Z043.datum436.exponent
    Elkies28.K28Z043.datum434.root Elkies28.K28Z043.datum435.root Elkies28.K28Z043.datum436.root
    90851 90852 90853
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum434 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum434 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum434 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum434 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum434 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90851, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum435 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum435 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum435 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum435 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum435 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90852, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum436 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum436 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum436 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum436 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum436 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90853, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148804) =
      [(90851, 2), (90852, 2), (90853, 2)])

/-- Fully split scalar CSR row 148805, above 1173539. -/
theorem row_148805 : ordinaryPi (FullData.A.row (148805 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1173539) := ⟨Elkies28.K28Z043.datum439.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148805 : Fin 149155) 1173539
    Elkies28.K28Z043.datum439.translatedRoot Elkies28.K28Z043.datum440.translatedRoot Elkies28.K28Z043.datum441.translatedRoot
    Elkies28.K28Z043.datum439.exponent Elkies28.K28Z043.datum440.exponent Elkies28.K28Z043.datum441.exponent
    Elkies28.K28Z043.datum439.root Elkies28.K28Z043.datum440.root Elkies28.K28Z043.datum441.root
    90856 90857 90858
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum439 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum439 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum439 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum439 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum439 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90856, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum440 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum440 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum440 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum440 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum440 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90857, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum441 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum441 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum441 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum441 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum441 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90858, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148805) =
      [(90856, 2), (90857, 2), (90858, 2)])

/-- Fully split scalar CSR row 148806, above 1173551. -/
theorem row_148806 : ordinaryPi (FullData.A.row (148806 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1173551) := ⟨Elkies28.K28Z043.datum443.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148806 : Fin 149155) 1173551
    Elkies28.K28Z043.datum443.translatedRoot Elkies28.K28Z043.datum444.translatedRoot Elkies28.K28Z043.datum445.translatedRoot
    Elkies28.K28Z043.datum443.exponent Elkies28.K28Z043.datum444.exponent Elkies28.K28Z043.datum445.exponent
    Elkies28.K28Z043.datum443.root Elkies28.K28Z043.datum444.root Elkies28.K28Z043.datum445.root
    90860 90861 90862
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum443 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum443 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum443 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum443 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum443 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90860, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum444 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum444 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum444 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum444 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum444 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90861, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum445 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum445 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum445 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum445 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum445 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90862, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148806) =
      [(90860, 2), (90861, 2), (90862, 2)])

/-- Fully split scalar CSR row 148807, above 1173587. -/
theorem row_148807 : ordinaryPi (FullData.A.row (148807 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1173587) := ⟨Elkies28.K28Z043.datum448.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148807 : Fin 149155) 1173587
    Elkies28.K28Z043.datum448.translatedRoot Elkies28.K28Z043.datum449.translatedRoot Elkies28.K28Z043.datum450.translatedRoot
    Elkies28.K28Z043.datum448.exponent Elkies28.K28Z043.datum449.exponent Elkies28.K28Z043.datum450.exponent
    Elkies28.K28Z043.datum448.root Elkies28.K28Z043.datum449.root Elkies28.K28Z043.datum450.root
    90865 90866 90867
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum448 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum448 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum448 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum448 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum448 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90865, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum449 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum449 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum449 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum449 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum449 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90866, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum450 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum450 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum450 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum450 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum450 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90867, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148807) =
      [(90865, 2), (90866, 2), (90867, 2)])

/-- Fully split scalar CSR row 148808, above 1173589. -/
theorem row_148808 : ordinaryPi (FullData.A.row (148808 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1173589) := ⟨Elkies28.K28Z043.datum451.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148808 : Fin 149155) 1173589
    Elkies28.K28Z043.datum451.translatedRoot Elkies28.K28Z043.datum452.translatedRoot Elkies28.K28Z043.datum453.translatedRoot
    Elkies28.K28Z043.datum451.exponent Elkies28.K28Z043.datum452.exponent Elkies28.K28Z043.datum453.exponent
    Elkies28.K28Z043.datum451.root Elkies28.K28Z043.datum452.root Elkies28.K28Z043.datum453.root
    90868 90869 90870
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum451 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum451 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum451 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum451 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum451 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90868, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum452 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum452 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum452 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum452 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum452 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90869, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum453 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum453 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum453 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum453 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum453 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90870, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148808) =
      [(90868, 2), (90869, 2), (90870, 2)])

/-- Fully split scalar CSR row 148809, above 1173617. -/
theorem row_148809 : ordinaryPi (FullData.A.row (148809 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1173617) := ⟨Elkies28.K28Z043.datum455.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148809 : Fin 149155) 1173617
    Elkies28.K28Z043.datum455.translatedRoot Elkies28.K28Z043.datum456.translatedRoot Elkies28.K28Z043.datum457.translatedRoot
    Elkies28.K28Z043.datum455.exponent Elkies28.K28Z043.datum456.exponent Elkies28.K28Z043.datum457.exponent
    Elkies28.K28Z043.datum455.root Elkies28.K28Z043.datum456.root Elkies28.K28Z043.datum457.root
    90872 90873 90874
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum455 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum455 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum455 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum455 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum455 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90872, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum456 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum456 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum456 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum456 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum456 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90873, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum457 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum457 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum457 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum457 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum457 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90874, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148809) =
      [(90872, 2), (90873, 2), (90874, 2)])

/-- Fully split scalar CSR row 148810, above 1173749. -/
theorem row_148810 : ordinaryPi (FullData.A.row (148810 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1173749) := ⟨Elkies28.K28Z043.datum459.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148810 : Fin 149155) 1173749
    Elkies28.K28Z043.datum459.translatedRoot Elkies28.K28Z043.datum460.translatedRoot Elkies28.K28Z043.datum461.translatedRoot
    Elkies28.K28Z043.datum459.exponent Elkies28.K28Z043.datum460.exponent Elkies28.K28Z043.datum461.exponent
    Elkies28.K28Z043.datum459.root Elkies28.K28Z043.datum460.root Elkies28.K28Z043.datum461.root
    90876 90877 90878
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum459 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum459 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum459 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum459 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum459 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90876, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum460 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum460 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum460 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum460 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum460 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90877, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum461 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum461 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum461 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum461 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum461 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90878, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148810) =
      [(90876, 2), (90877, 2), (90878, 2)])

/-- Fully split scalar CSR row 148811, above 1173787. -/
theorem row_148811 : ordinaryPi (FullData.A.row (148811 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1173787) := ⟨Elkies28.K28Z043.datum462.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148811 : Fin 149155) 1173787
    Elkies28.K28Z043.datum462.translatedRoot Elkies28.K28Z043.datum463.translatedRoot Elkies28.K28Z043.datum464.translatedRoot
    Elkies28.K28Z043.datum462.exponent Elkies28.K28Z043.datum463.exponent Elkies28.K28Z043.datum464.exponent
    Elkies28.K28Z043.datum462.root Elkies28.K28Z043.datum463.root Elkies28.K28Z043.datum464.root
    90879 90880 90881
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum462 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum462 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum462 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum462 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum462 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90879, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum463 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum463 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum463 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum463 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum463 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90880, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum464 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum464 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum464 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum464 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum464 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90881, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148811) =
      [(90879, 2), (90880, 2), (90881, 2)])

/-- Fully split scalar CSR row 148812, above 1173841. -/
theorem row_148812 : ordinaryPi (FullData.A.row (148812 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1173841) := ⟨Elkies28.K28Z043.datum468.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148812 : Fin 149155) 1173841
    Elkies28.K28Z043.datum468.translatedRoot Elkies28.K28Z043.datum469.translatedRoot Elkies28.K28Z043.datum470.translatedRoot
    Elkies28.K28Z043.datum468.exponent Elkies28.K28Z043.datum469.exponent Elkies28.K28Z043.datum470.exponent
    Elkies28.K28Z043.datum468.root Elkies28.K28Z043.datum469.root Elkies28.K28Z043.datum470.root
    90885 90886 90887
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum468 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum468 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum468 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum468 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum468 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90885, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum469 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum469 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum469 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum469 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum469 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90886, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum470 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum470 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum470 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum470 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum470 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90887, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148812) =
      [(90885, 2), (90886, 2), (90887, 2)])

/-- Fully split scalar CSR row 148813, above 1173881. -/
theorem row_148813 : ordinaryPi (FullData.A.row (148813 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1173881) := ⟨Elkies28.K28Z043.datum472.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148813 : Fin 149155) 1173881
    Elkies28.K28Z043.datum472.translatedRoot Elkies28.K28Z043.datum473.translatedRoot Elkies28.K28Z043.datum474.translatedRoot
    Elkies28.K28Z043.datum472.exponent Elkies28.K28Z043.datum473.exponent Elkies28.K28Z043.datum474.exponent
    Elkies28.K28Z043.datum472.root Elkies28.K28Z043.datum473.root Elkies28.K28Z043.datum474.root
    90889 90890 90891
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum472 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum472 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum472 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum472 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum472 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90889, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum473 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum473 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum473 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum473 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum473 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90890, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum474 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum474 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum474 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum474 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum474 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90891, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148813) =
      [(90889, 2), (90890, 2), (90891, 2)])

/-- Fully split scalar CSR row 148814, above 1174031. -/
theorem row_148814 : ordinaryPi (FullData.A.row (148814 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1174031) := ⟨Elkies28.K28Z043.datum482.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148814 : Fin 149155) 1174031
    Elkies28.K28Z043.datum482.translatedRoot Elkies28.K28Z043.datum483.translatedRoot Elkies28.K28Z043.datum484.translatedRoot
    Elkies28.K28Z043.datum482.exponent Elkies28.K28Z043.datum483.exponent Elkies28.K28Z043.datum484.exponent
    Elkies28.K28Z043.datum482.root Elkies28.K28Z043.datum483.root Elkies28.K28Z043.datum484.root
    90899 90900 90901
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum482 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum482 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum482 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum482 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum482 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90899, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum483 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum483 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum483 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum483 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum483 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90900, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum484 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum484 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum484 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum484 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum484 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90901, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148814) =
      [(90899, 2), (90900, 2), (90901, 2)])

/-- Fully split scalar CSR row 148815, above 1174079. -/
theorem row_148815 : ordinaryPi (FullData.A.row (148815 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1174079) := ⟨Elkies28.K28Z043.datum487.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148815 : Fin 149155) 1174079
    Elkies28.K28Z043.datum487.translatedRoot Elkies28.K28Z043.datum488.translatedRoot Elkies28.K28Z043.datum489.translatedRoot
    Elkies28.K28Z043.datum487.exponent Elkies28.K28Z043.datum488.exponent Elkies28.K28Z043.datum489.exponent
    Elkies28.K28Z043.datum487.root Elkies28.K28Z043.datum488.root Elkies28.K28Z043.datum489.root
    90904 90905 90906
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum487 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum487 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum487 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum487 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum487 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90904, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum488 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum488 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum488 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum488 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum488 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90905, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum489 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum489 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum489 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum489 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum489 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90906, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148815) =
      [(90904, 2), (90905, 2), (90906, 2)])

/-- Fully split scalar CSR row 148816, above 1174093. -/
theorem row_148816 : ordinaryPi (FullData.A.row (148816 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1174093) := ⟨Elkies28.K28Z043.datum490.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148816 : Fin 149155) 1174093
    Elkies28.K28Z043.datum490.translatedRoot Elkies28.K28Z043.datum491.translatedRoot Elkies28.K28Z043.datum492.translatedRoot
    Elkies28.K28Z043.datum490.exponent Elkies28.K28Z043.datum491.exponent Elkies28.K28Z043.datum492.exponent
    Elkies28.K28Z043.datum490.root Elkies28.K28Z043.datum491.root Elkies28.K28Z043.datum492.root
    90907 90908 90909
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum490 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum490 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum490 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum490 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum490 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90907, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum491 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum491 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum491 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum491 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum491 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90908, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum492 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum492 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum492 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum492 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum492 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90909, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148816) =
      [(90907, 2), (90908, 2), (90909, 2)])

/-- Fully split scalar CSR row 148817, above 1174163. -/
theorem row_148817 : ordinaryPi (FullData.A.row (148817 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1174163) := ⟨Elkies28.K28Z043.datum495.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148817 : Fin 149155) 1174163
    Elkies28.K28Z043.datum495.translatedRoot Elkies28.K28Z043.datum496.translatedRoot Elkies28.K28Z043.datum497.translatedRoot
    Elkies28.K28Z043.datum495.exponent Elkies28.K28Z043.datum496.exponent Elkies28.K28Z043.datum497.exponent
    Elkies28.K28Z043.datum495.root Elkies28.K28Z043.datum496.root Elkies28.K28Z043.datum497.root
    90912 90913 90914
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum495 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum495 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum495 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum495 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum495 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90912, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum496 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum496 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum496 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum496 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum496 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90913, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum497 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum497 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum497 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum497 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum497 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90914, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148817) =
      [(90912, 2), (90913, 2), (90914, 2)])

/-- Fully split scalar CSR row 148818, above 1174301. -/
theorem row_148818 : ordinaryPi (FullData.A.row (148818 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1174301) := ⟨Elkies28.K28Z043.datum504.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148818 : Fin 149155) 1174301
    Elkies28.K28Z043.datum504.translatedRoot Elkies28.K28Z043.datum505.translatedRoot Elkies28.K28Z043.datum506.translatedRoot
    Elkies28.K28Z043.datum504.exponent Elkies28.K28Z043.datum505.exponent Elkies28.K28Z043.datum506.exponent
    Elkies28.K28Z043.datum504.root Elkies28.K28Z043.datum505.root Elkies28.K28Z043.datum506.root
    90921 90922 90923
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum504 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum504 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum504 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum504 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum504 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90921, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum505 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum505 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum505 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum505 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum505 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90922, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum506 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum506 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum506 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum506 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum506 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90923, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148818) =
      [(90921, 2), (90922, 2), (90923, 2)])

/-- Fully split scalar CSR row 148819, above 1174331. -/
theorem row_148819 : ordinaryPi (FullData.A.row (148819 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1174331) := ⟨Elkies28.K28Z043.datum508.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148819 : Fin 149155) 1174331
    Elkies28.K28Z043.datum508.translatedRoot Elkies28.K28Z043.datum509.translatedRoot Elkies28.K28Z043.datum510.translatedRoot
    Elkies28.K28Z043.datum508.exponent Elkies28.K28Z043.datum509.exponent Elkies28.K28Z043.datum510.exponent
    Elkies28.K28Z043.datum508.root Elkies28.K28Z043.datum509.root Elkies28.K28Z043.datum510.root
    90925 90926 90927
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum508 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum508 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum508 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum508 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum508 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90925, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum509 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum509 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum509 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum509 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum509 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90926, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum510 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum510 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum510 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum510 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum510 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90927, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148819) =
      [(90925, 2), (90926, 2), (90927, 2)])

/-- Fully split scalar CSR row 148820, above 1174361. -/
theorem row_148820 : ordinaryPi (FullData.A.row (148820 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1174361) := ⟨Elkies28.K28Z043.datum513.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148820 : Fin 149155) 1174361
    Elkies28.K28Z043.datum513.translatedRoot Elkies28.K28Z043.datum514.translatedRoot Elkies28.K28Z043.datum515.translatedRoot
    Elkies28.K28Z043.datum513.exponent Elkies28.K28Z043.datum514.exponent Elkies28.K28Z043.datum515.exponent
    Elkies28.K28Z043.datum513.root Elkies28.K28Z043.datum514.root Elkies28.K28Z043.datum515.root
    90930 90931 90932
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum513 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum513 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum513 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum513 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum513 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90930, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum514 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum514 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum514 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum514 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum514 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90931, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum515 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum515 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum515 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum515 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum515 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90932, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148820) =
      [(90930, 2), (90931, 2), (90932, 2)])

/-- Fully split scalar CSR row 148821, above 1174469. -/
theorem row_148821 : ordinaryPi (FullData.A.row (148821 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1174469) := ⟨Elkies28.K28Z043.datum519.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148821 : Fin 149155) 1174469
    Elkies28.K28Z043.datum519.translatedRoot Elkies28.K28Z043.datum520.translatedRoot Elkies28.K28Z043.datum521.translatedRoot
    Elkies28.K28Z043.datum519.exponent Elkies28.K28Z043.datum520.exponent Elkies28.K28Z043.datum521.exponent
    Elkies28.K28Z043.datum519.root Elkies28.K28Z043.datum520.root Elkies28.K28Z043.datum521.root
    90936 90937 90938
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum519 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum519 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum519 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum519 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum519 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90936, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum520 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum520 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum520 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum520 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum520 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90937, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum521 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum521 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum521 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum521 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum521 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90938, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148821) =
      [(90936, 2), (90937, 2), (90938, 2)])

/-- Fully split scalar CSR row 148822, above 1174477. -/
theorem row_148822 : ordinaryPi (FullData.A.row (148822 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1174477) := ⟨Elkies28.K28Z043.datum522.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148822 : Fin 149155) 1174477
    Elkies28.K28Z043.datum522.translatedRoot Elkies28.K28Z043.datum523.translatedRoot Elkies28.K28Z043.datum524.translatedRoot
    Elkies28.K28Z043.datum522.exponent Elkies28.K28Z043.datum523.exponent Elkies28.K28Z043.datum524.exponent
    Elkies28.K28Z043.datum522.root Elkies28.K28Z043.datum523.root Elkies28.K28Z043.datum524.root
    90939 90940 90941
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum522 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum522 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum522 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum522 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum522 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90939, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum523 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum523 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum523 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum523 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum523 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90940, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum524 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum524 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum524 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum524 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum524 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90941, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148822) =
      [(90939, 2), (90940, 2), (90941, 2)])

/-- Fully split scalar CSR row 148823, above 1174487. -/
theorem row_148823 : ordinaryPi (FullData.A.row (148823 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1174487) := ⟨Elkies28.K28Z043.datum525.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148823 : Fin 149155) 1174487
    Elkies28.K28Z043.datum525.translatedRoot Elkies28.K28Z043.datum526.translatedRoot Elkies28.K28Z043.datum527.translatedRoot
    Elkies28.K28Z043.datum525.exponent Elkies28.K28Z043.datum526.exponent Elkies28.K28Z043.datum527.exponent
    Elkies28.K28Z043.datum525.root Elkies28.K28Z043.datum526.root Elkies28.K28Z043.datum527.root
    90942 90943 90944
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum525 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum525 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum525 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum525 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum525 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90942, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum526 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum526 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum526 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum526 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum526 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90943, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum527 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum527 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum527 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum527 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum527 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90944, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148823) =
      [(90942, 2), (90943, 2), (90944, 2)])

/-- Fully split scalar CSR row 148824, above 1174507. -/
theorem row_148824 : ordinaryPi (FullData.A.row (148824 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1174507) := ⟨Elkies28.K28Z043.datum528.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148824 : Fin 149155) 1174507
    Elkies28.K28Z043.datum528.translatedRoot Elkies28.K28Z043.datum529.translatedRoot Elkies28.K28Z043.datum530.translatedRoot
    Elkies28.K28Z043.datum528.exponent Elkies28.K28Z043.datum529.exponent Elkies28.K28Z043.datum530.exponent
    Elkies28.K28Z043.datum528.root Elkies28.K28Z043.datum529.root Elkies28.K28Z043.datum530.root
    90945 90946 90947
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum528 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum528 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum528 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum528 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum528 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90945, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum529 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum529 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum529 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum529 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum529 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90946, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum530 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum530 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum530 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum530 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum530 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90947, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148824) =
      [(90945, 2), (90946, 2), (90947, 2)])

/-- Fully split scalar CSR row 148825, above 1174601. -/
theorem row_148825 : ordinaryPi (FullData.A.row (148825 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1174601) := ⟨Elkies28.K28Z043.datum533.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148825 : Fin 149155) 1174601
    Elkies28.K28Z043.datum533.translatedRoot Elkies28.K28Z043.datum534.translatedRoot Elkies28.K28Z043.datum535.translatedRoot
    Elkies28.K28Z043.datum533.exponent Elkies28.K28Z043.datum534.exponent Elkies28.K28Z043.datum535.exponent
    Elkies28.K28Z043.datum533.root Elkies28.K28Z043.datum534.root Elkies28.K28Z043.datum535.root
    90950 90951 90952
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum533 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum533 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum533 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum533 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum533 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90950, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum534 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum534 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum534 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum534 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum534 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90951, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum535 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum535 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum535 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum535 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum535 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90952, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148825) =
      [(90950, 2), (90951, 2), (90952, 2)])

/-- Fully split scalar CSR row 148826, above 1174687. -/
theorem row_148826 : ordinaryPi (FullData.A.row (148826 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1174687) := ⟨Elkies28.K28Z043.datum539.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148826 : Fin 149155) 1174687
    Elkies28.K28Z043.datum539.translatedRoot Elkies28.K28Z043.datum540.translatedRoot Elkies28.K28Z043.datum541.translatedRoot
    Elkies28.K28Z043.datum539.exponent Elkies28.K28Z043.datum540.exponent Elkies28.K28Z043.datum541.exponent
    Elkies28.K28Z043.datum539.root Elkies28.K28Z043.datum540.root Elkies28.K28Z043.datum541.root
    90956 90957 90958
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum539 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum539 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum539 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum539 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum539 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90956, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum540 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum540 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum540 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum540 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum540 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90957, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum541 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum541 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum541 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum541 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum541 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90958, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148826) =
      [(90956, 2), (90957, 2), (90958, 2)])

/-- Fully split scalar CSR row 148827, above 1174727. -/
theorem row_148827 : ordinaryPi (FullData.A.row (148827 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1174727) := ⟨Elkies28.K28Z043.datum544.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148827 : Fin 149155) 1174727
    Elkies28.K28Z043.datum544.translatedRoot Elkies28.K28Z043.datum545.translatedRoot Elkies28.K28Z043.datum546.translatedRoot
    Elkies28.K28Z043.datum544.exponent Elkies28.K28Z043.datum545.exponent Elkies28.K28Z043.datum546.exponent
    Elkies28.K28Z043.datum544.root Elkies28.K28Z043.datum545.root Elkies28.K28Z043.datum546.root
    90961 90962 90963
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum544 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum544 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum544 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum544 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum544 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90961, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum545 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum545 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum545 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum545 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum545 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90962, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum546 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum546 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum546 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum546 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum546 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90963, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148827) =
      [(90961, 2), (90962, 2), (90963, 2)])

/-- Fully split scalar CSR row 148828, above 1174763. -/
theorem row_148828 : ordinaryPi (FullData.A.row (148828 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1174763) := ⟨Elkies28.K28Z043.datum548.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148828 : Fin 149155) 1174763
    Elkies28.K28Z043.datum548.translatedRoot Elkies28.K28Z043.datum549.translatedRoot Elkies28.K28Z043.datum550.translatedRoot
    Elkies28.K28Z043.datum548.exponent Elkies28.K28Z043.datum549.exponent Elkies28.K28Z043.datum550.exponent
    Elkies28.K28Z043.datum548.root Elkies28.K28Z043.datum549.root Elkies28.K28Z043.datum550.root
    90965 90966 90967
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum548 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum548 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum548 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum548 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum548 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90965, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum549 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum549 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum549 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum549 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum549 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90966, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum550 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum550 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum550 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum550 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum550 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90967, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148828) =
      [(90965, 2), (90966, 2), (90967, 2)])

/-- Fully split scalar CSR row 148829, above 1174847. -/
theorem row_148829 : ordinaryPi (FullData.A.row (148829 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1174847) := ⟨Elkies28.K28Z043.datum556.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148829 : Fin 149155) 1174847
    Elkies28.K28Z043.datum556.translatedRoot Elkies28.K28Z043.datum557.translatedRoot Elkies28.K28Z043.datum558.translatedRoot
    Elkies28.K28Z043.datum556.exponent Elkies28.K28Z043.datum557.exponent Elkies28.K28Z043.datum558.exponent
    Elkies28.K28Z043.datum556.root Elkies28.K28Z043.datum557.root Elkies28.K28Z043.datum558.root
    90973 90974 90975
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum556 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum556 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum556 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum556 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum556 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90973, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum557 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum557 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum557 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum557 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum557 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90974, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum558 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum558 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum558 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum558 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum558 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90975, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148829) =
      [(90973, 2), (90974, 2), (90975, 2)])

/-- Fully split scalar CSR row 148830, above 1174919. -/
theorem row_148830 : ordinaryPi (FullData.A.row (148830 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1174919) := ⟨Elkies28.K28Z043.datum562.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148830 : Fin 149155) 1174919
    Elkies28.K28Z043.datum562.translatedRoot Elkies28.K28Z043.datum563.translatedRoot Elkies28.K28Z043.datum564.translatedRoot
    Elkies28.K28Z043.datum562.exponent Elkies28.K28Z043.datum563.exponent Elkies28.K28Z043.datum564.exponent
    Elkies28.K28Z043.datum562.root Elkies28.K28Z043.datum563.root Elkies28.K28Z043.datum564.root
    90979 90980 90981
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum562 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum562 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum562 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum562 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum562 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90979, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum563 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum563 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum563 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum563 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum563 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90980, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum564 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum564 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum564 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum564 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum564 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90981, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148830) =
      [(90979, 2), (90980, 2), (90981, 2)])

/-- Fully split scalar CSR row 148831, above 1174949. -/
theorem row_148831 : ordinaryPi (FullData.A.row (148831 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1174949) := ⟨Elkies28.K28Z043.datum565.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148831 : Fin 149155) 1174949
    Elkies28.K28Z043.datum565.translatedRoot Elkies28.K28Z043.datum566.translatedRoot Elkies28.K28Z043.datum567.translatedRoot
    Elkies28.K28Z043.datum565.exponent Elkies28.K28Z043.datum566.exponent Elkies28.K28Z043.datum567.exponent
    Elkies28.K28Z043.datum565.root Elkies28.K28Z043.datum566.root Elkies28.K28Z043.datum567.root
    90982 90983 90984
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum565 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum565 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum565 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum565 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum565 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90982, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum566 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum566 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum566 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum566 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum566 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90983, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum567 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum567 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum567 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum567 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum567 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90984, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148831) =
      [(90982, 2), (90983, 2), (90984, 2)])

/-- Fully split scalar CSR row 148832, above 1175003. -/
theorem row_148832 : ordinaryPi (FullData.A.row (148832 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1175003) := ⟨Elkies28.K28Z043.datum570.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148832 : Fin 149155) 1175003
    Elkies28.K28Z043.datum570.translatedRoot Elkies28.K28Z043.datum571.translatedRoot Elkies28.K28Z043.datum572.translatedRoot
    Elkies28.K28Z043.datum570.exponent Elkies28.K28Z043.datum571.exponent Elkies28.K28Z043.datum572.exponent
    Elkies28.K28Z043.datum570.root Elkies28.K28Z043.datum571.root Elkies28.K28Z043.datum572.root
    90987 90988 90989
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum570 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum570 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum570 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum570 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum570 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90987, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum571 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum571 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum571 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum571 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum571 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum572 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum572 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum572 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum572 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum572 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90989, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148832) =
      [(90987, 2), (90988, 2), (90989, 2)])

/-- Fully split scalar CSR row 148833, above 1175173. -/
theorem row_148833 : ordinaryPi (FullData.A.row (148833 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1175173) := ⟨Elkies28.K28Z043.datum575.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148833 : Fin 149155) 1175173
    Elkies28.K28Z043.datum575.translatedRoot Elkies28.K28Z043.datum576.translatedRoot Elkies28.K28Z043.datum577.translatedRoot
    Elkies28.K28Z043.datum575.exponent Elkies28.K28Z043.datum576.exponent Elkies28.K28Z043.datum577.exponent
    Elkies28.K28Z043.datum575.root Elkies28.K28Z043.datum576.root Elkies28.K28Z043.datum577.root
    90992 90993 90994
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum575 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum575 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum575 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum575 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum575 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90992, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum576 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum576 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum576 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum576 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum576 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90993, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum577 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum577 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum577 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum577 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum577 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90994, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148833) =
      [(90992, 2), (90993, 2), (90994, 2)])

/-- Fully split scalar CSR row 148834, above 1175243. -/
theorem row_148834 : ordinaryPi (FullData.A.row (148834 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1175243) := ⟨Elkies28.K28Z043.datum579.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148834 : Fin 149155) 1175243
    Elkies28.K28Z043.datum579.translatedRoot Elkies28.K28Z043.datum580.translatedRoot Elkies28.K28Z043.datum581.translatedRoot
    Elkies28.K28Z043.datum579.exponent Elkies28.K28Z043.datum580.exponent Elkies28.K28Z043.datum581.exponent
    Elkies28.K28Z043.datum579.root Elkies28.K28Z043.datum580.root Elkies28.K28Z043.datum581.root
    90996 90997 90998
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum579 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum579 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum579 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum579 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum579 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90996, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum580 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum580 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum580 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum580 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum580 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90997, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum581 ∈ Elkies28.K28C454.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum581 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum581 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum581 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum581 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90998, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148834) =
      [(90996, 2), (90997, 2), (90998, 2)])

/-- Fully split scalar CSR row 148835, above 1175591. -/
theorem row_148835 : ordinaryPi (FullData.A.row (148835 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1175591) := ⟨Elkies28.K28Z043.datum594.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148835 : Fin 149155) 1175591
    Elkies28.K28Z043.datum594.translatedRoot Elkies28.K28Z043.datum595.translatedRoot Elkies28.K28Z043.datum596.translatedRoot
    Elkies28.K28Z043.datum594.exponent Elkies28.K28Z043.datum595.exponent Elkies28.K28Z043.datum596.exponent
    Elkies28.K28Z043.datum594.root Elkies28.K28Z043.datum595.root Elkies28.K28Z043.datum596.root
    91011 91012 91013
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum594 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum594 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum594 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum594 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum594 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91011, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum595 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum595 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum595 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum595 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum595 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91012, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum596 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum596 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum596 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum596 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum596 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91013, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148835) =
      [(91011, 2), (91012, 2), (91013, 2)])

/-- Fully split scalar CSR row 148836, above 1175617. -/
theorem row_148836 : ordinaryPi (FullData.A.row (148836 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1175617) := ⟨Elkies28.K28Z043.datum597.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148836 : Fin 149155) 1175617
    Elkies28.K28Z043.datum597.translatedRoot Elkies28.K28Z043.datum598.translatedRoot Elkies28.K28Z043.datum599.translatedRoot
    Elkies28.K28Z043.datum597.exponent Elkies28.K28Z043.datum598.exponent Elkies28.K28Z043.datum599.exponent
    Elkies28.K28Z043.datum597.root Elkies28.K28Z043.datum598.root Elkies28.K28Z043.datum599.root
    91014 91015 91016
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum597 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum597 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum597 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum597 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum597 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91014, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum598 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum598 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum598 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum598 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum598 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91015, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum599 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum599 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum599 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum599 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum599 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91016, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148836) =
      [(91014, 2), (91015, 2), (91016, 2)])

/-- Fully split scalar CSR row 148837, above 1175791. -/
theorem row_148837 : ordinaryPi (FullData.A.row (148837 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1175791) := ⟨Elkies28.K28Z043.datum608.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148837 : Fin 149155) 1175791
    Elkies28.K28Z043.datum608.translatedRoot Elkies28.K28Z043.datum609.translatedRoot Elkies28.K28Z043.datum610.translatedRoot
    Elkies28.K28Z043.datum608.exponent Elkies28.K28Z043.datum609.exponent Elkies28.K28Z043.datum610.exponent
    Elkies28.K28Z043.datum608.root Elkies28.K28Z043.datum609.root Elkies28.K28Z043.datum610.root
    91025 91026 91027
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum608 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum608 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum608 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum608 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum608 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91025, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum609 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum609 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum609 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum609 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum609 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91026, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum610 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum610 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum610 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum610 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum610 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91027, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148837) =
      [(91025, 2), (91026, 2), (91027, 2)])

/-- Fully split scalar CSR row 148838, above 1175963. -/
theorem row_148838 : ordinaryPi (FullData.A.row (148838 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1175963) := ⟨Elkies28.K28Z043.datum622.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148838 : Fin 149155) 1175963
    Elkies28.K28Z043.datum622.translatedRoot Elkies28.K28Z043.datum623.translatedRoot Elkies28.K28Z043.datum624.translatedRoot
    Elkies28.K28Z043.datum622.exponent Elkies28.K28Z043.datum623.exponent Elkies28.K28Z043.datum624.exponent
    Elkies28.K28Z043.datum622.root Elkies28.K28Z043.datum623.root Elkies28.K28Z043.datum624.root
    91039 91040 91041
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum622 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum622 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum622 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum622 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum622 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91039, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum623 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum623 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum623 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum623 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum623 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91040, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum624 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum624 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum624 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum624 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum624 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91041, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148838) =
      [(91039, 2), (91040, 2), (91041, 2)])

/-- Fully split scalar CSR row 148839, above 1176137. -/
theorem row_148839 : ordinaryPi (FullData.A.row (148839 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1176137) := ⟨Elkies28.K28Z043.datum632.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148839 : Fin 149155) 1176137
    Elkies28.K28Z043.datum632.translatedRoot Elkies28.K28Z043.datum633.translatedRoot Elkies28.K28Z043.datum634.translatedRoot
    Elkies28.K28Z043.datum632.exponent Elkies28.K28Z043.datum633.exponent Elkies28.K28Z043.datum634.exponent
    Elkies28.K28Z043.datum632.root Elkies28.K28Z043.datum633.root Elkies28.K28Z043.datum634.root
    91049 91050 91051
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum632 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum632 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum632 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum632 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum632 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91049, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum633 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum633 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum633 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum633 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum633 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91050, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum634 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum634 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum634 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum634 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum634 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91051, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148839) =
      [(91049, 2), (91050, 2), (91051, 2)])

/-- Fully split scalar CSR row 148840, above 1176163. -/
theorem row_148840 : ordinaryPi (FullData.A.row (148840 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1176163) := ⟨Elkies28.K28Z043.datum635.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148840 : Fin 149155) 1176163
    Elkies28.K28Z043.datum635.translatedRoot Elkies28.K28Z043.datum636.translatedRoot Elkies28.K28Z043.datum637.translatedRoot
    Elkies28.K28Z043.datum635.exponent Elkies28.K28Z043.datum636.exponent Elkies28.K28Z043.datum637.exponent
    Elkies28.K28Z043.datum635.root Elkies28.K28Z043.datum636.root Elkies28.K28Z043.datum637.root
    91052 91053 91054
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum635 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum635 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum635 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum635 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum635 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91052, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum636 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum636 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum636 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum636 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum636 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91053, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum637 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum637 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum637 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum637 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum637 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91054, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148840) =
      [(91052, 2), (91053, 2), (91054, 2)])

/-- Fully split scalar CSR row 148841, above 1176353. -/
theorem row_148841 : ordinaryPi (FullData.A.row (148841 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1176353) := ⟨Elkies28.K28Z043.datum645.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148841 : Fin 149155) 1176353
    Elkies28.K28Z043.datum645.translatedRoot Elkies28.K28Z043.datum646.translatedRoot Elkies28.K28Z043.datum647.translatedRoot
    Elkies28.K28Z043.datum645.exponent Elkies28.K28Z043.datum646.exponent Elkies28.K28Z043.datum647.exponent
    Elkies28.K28Z043.datum645.root Elkies28.K28Z043.datum646.root Elkies28.K28Z043.datum647.root
    91062 91063 91064
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum645 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum645 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum645 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum645 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum645 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91062, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum646 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum646 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum646 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum646 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum646 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91063, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum647 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum647 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum647 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum647 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum647 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91064, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148841) =
      [(91062, 2), (91063, 2), (91064, 2)])

/-- Fully split scalar CSR row 148842, above 1176367. -/
theorem row_148842 : ordinaryPi (FullData.A.row (148842 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1176367) := ⟨Elkies28.K28Z043.datum648.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148842 : Fin 149155) 1176367
    Elkies28.K28Z043.datum648.translatedRoot Elkies28.K28Z043.datum649.translatedRoot Elkies28.K28Z043.datum650.translatedRoot
    Elkies28.K28Z043.datum648.exponent Elkies28.K28Z043.datum649.exponent Elkies28.K28Z043.datum650.exponent
    Elkies28.K28Z043.datum648.root Elkies28.K28Z043.datum649.root Elkies28.K28Z043.datum650.root
    91065 91066 91067
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum648 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum648 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum648 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum648 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum648 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91065, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum649 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum649 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum649 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum649 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum649 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91066, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum650 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum650 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum650 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum650 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum650 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91067, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148842) =
      [(91065, 2), (91066, 2), (91067, 2)])

/-- Fully split scalar CSR row 148843, above 1176463. -/
theorem row_148843 : ordinaryPi (FullData.A.row (148843 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1176463) := ⟨Elkies28.K28Z043.datum653.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148843 : Fin 149155) 1176463
    Elkies28.K28Z043.datum653.translatedRoot Elkies28.K28Z043.datum654.translatedRoot Elkies28.K28Z043.datum655.translatedRoot
    Elkies28.K28Z043.datum653.exponent Elkies28.K28Z043.datum654.exponent Elkies28.K28Z043.datum655.exponent
    Elkies28.K28Z043.datum653.root Elkies28.K28Z043.datum654.root Elkies28.K28Z043.datum655.root
    91070 91071 91072
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum653 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum653 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum653 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum653 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum653 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum654 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum654 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum654 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum654 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum654 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91071, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum655 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum655 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum655 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum655 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum655 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91072, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148843) =
      [(91070, 2), (91071, 2), (91072, 2)])

/-- Fully split scalar CSR row 148844, above 1176557. -/
theorem row_148844 : ordinaryPi (FullData.A.row (148844 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1176557) := ⟨Elkies28.K28Z043.datum658.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148844 : Fin 149155) 1176557
    Elkies28.K28Z043.datum658.translatedRoot Elkies28.K28Z043.datum659.translatedRoot Elkies28.K28Z043.datum660.translatedRoot
    Elkies28.K28Z043.datum658.exponent Elkies28.K28Z043.datum659.exponent Elkies28.K28Z043.datum660.exponent
    Elkies28.K28Z043.datum658.root Elkies28.K28Z043.datum659.root Elkies28.K28Z043.datum660.root
    91075 91076 91077
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum658 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum658 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum658 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum658 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum658 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91075, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum659 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum659 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum659 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum659 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum659 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91076, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum660 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum660 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum660 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum660 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum660 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91077, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148844) =
      [(91075, 2), (91076, 2), (91077, 2)])

/-- Fully split scalar CSR row 148845, above 1176737. -/
theorem row_148845 : ordinaryPi (FullData.A.row (148845 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1176737) := ⟨Elkies28.K28Z043.datum668.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148845 : Fin 149155) 1176737
    Elkies28.K28Z043.datum668.translatedRoot Elkies28.K28Z043.datum669.translatedRoot Elkies28.K28Z043.datum670.translatedRoot
    Elkies28.K28Z043.datum668.exponent Elkies28.K28Z043.datum669.exponent Elkies28.K28Z043.datum670.exponent
    Elkies28.K28Z043.datum668.root Elkies28.K28Z043.datum669.root Elkies28.K28Z043.datum670.root
    91085 91086 91087
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum668 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum668 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum668 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum668 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum668 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91085, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum669 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum669 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum669 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum669 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum669 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum670 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum670 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum670 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum670 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum670 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91087, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148845) =
      [(91085, 2), (91086, 2), (91087, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
