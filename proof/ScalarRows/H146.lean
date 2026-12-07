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
/-- Fully split scalar CSR row 148246, above 1125053. -/
theorem row_148246 : ordinaryPi (FullData.A.row (148246 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1125053) := ⟨Elkies28.K28Z040.datum030.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148246 : Fin 149155) 1125053
    Elkies28.K28Z040.datum030.translatedRoot Elkies28.K28Z040.datum031.translatedRoot Elkies28.K28Z040.datum032.translatedRoot
    Elkies28.K28Z040.datum030.exponent Elkies28.K28Z040.datum031.exponent Elkies28.K28Z040.datum032.exponent
    Elkies28.K28Z040.datum030.root Elkies28.K28Z040.datum031.root Elkies28.K28Z040.datum032.root
    87447 87448 87449
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum030 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum030 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum030 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87447, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum031 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum031 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum031 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87448, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum032 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum032 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum032 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87449, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148246) =
      [(87447, 2), (87448, 2), (87449, 2)])

/-- Fully split scalar CSR row 148247, above 1125221. -/
theorem row_148247 : ordinaryPi (FullData.A.row (148247 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1125221) := ⟨Elkies28.K28Z040.datum039.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148247 : Fin 149155) 1125221
    Elkies28.K28Z040.datum039.translatedRoot Elkies28.K28Z040.datum040.translatedRoot Elkies28.K28Z040.datum041.translatedRoot
    Elkies28.K28Z040.datum039.exponent Elkies28.K28Z040.datum040.exponent Elkies28.K28Z040.datum041.exponent
    Elkies28.K28Z040.datum039.root Elkies28.K28Z040.datum040.root Elkies28.K28Z040.datum041.root
    87456 87457 87458
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum039 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum039 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum039 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87456, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum040 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum040 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum040 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87457, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum041 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum041 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum041 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87458, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148247) =
      [(87456, 2), (87457, 2), (87458, 2)])

/-- Fully split scalar CSR row 148248, above 1125253. -/
theorem row_148248 : ordinaryPi (FullData.A.row (148248 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1125253) := ⟨Elkies28.K28Z040.datum042.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148248 : Fin 149155) 1125253
    Elkies28.K28Z040.datum042.translatedRoot Elkies28.K28Z040.datum043.translatedRoot Elkies28.K28Z040.datum044.translatedRoot
    Elkies28.K28Z040.datum042.exponent Elkies28.K28Z040.datum043.exponent Elkies28.K28Z040.datum044.exponent
    Elkies28.K28Z040.datum042.root Elkies28.K28Z040.datum043.root Elkies28.K28Z040.datum044.root
    87459 87460 87461
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum042 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum042 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum042 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87459, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum043 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum043 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum043 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87460, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum044 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum044 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum044 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87461, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148248) =
      [(87459, 2), (87460, 2), (87461, 2)])

/-- Fully split scalar CSR row 148249, above 1125283. -/
theorem row_148249 : ordinaryPi (FullData.A.row (148249 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1125283) := ⟨Elkies28.K28Z040.datum045.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148249 : Fin 149155) 1125283
    Elkies28.K28Z040.datum045.translatedRoot Elkies28.K28Z040.datum046.translatedRoot Elkies28.K28Z040.datum047.translatedRoot
    Elkies28.K28Z040.datum045.exponent Elkies28.K28Z040.datum046.exponent Elkies28.K28Z040.datum047.exponent
    Elkies28.K28Z040.datum045.root Elkies28.K28Z040.datum046.root Elkies28.K28Z040.datum047.root
    87462 87463 87464
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum045 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum045 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum045 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87462, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum046 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum046 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum046 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87463, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum047 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum047 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum047 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87464, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148249) =
      [(87462, 2), (87463, 2), (87464, 2)])

/-- Fully split scalar CSR row 148250, above 1125391. -/
theorem row_148250 : ordinaryPi (FullData.A.row (148250 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1125391) := ⟨Elkies28.K28Z040.datum050.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148250 : Fin 149155) 1125391
    Elkies28.K28Z040.datum050.translatedRoot Elkies28.K28Z040.datum051.translatedRoot Elkies28.K28Z040.datum052.translatedRoot
    Elkies28.K28Z040.datum050.exponent Elkies28.K28Z040.datum051.exponent Elkies28.K28Z040.datum052.exponent
    Elkies28.K28Z040.datum050.root Elkies28.K28Z040.datum051.root Elkies28.K28Z040.datum052.root
    87467 87468 87469
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum050 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum050 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum050 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87467, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum051 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum051 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum051 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87468, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum052 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum052 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum052 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87469, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148250) =
      [(87467, 2), (87468, 2), (87469, 2)])

/-- Fully split scalar CSR row 148251, above 1125569. -/
theorem row_148251 : ordinaryPi (FullData.A.row (148251 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1125569) := ⟨Elkies28.K28Z040.datum061.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148251 : Fin 149155) 1125569
    Elkies28.K28Z040.datum061.translatedRoot Elkies28.K28Z040.datum062.translatedRoot Elkies28.K28Z040.datum063.translatedRoot
    Elkies28.K28Z040.datum061.exponent Elkies28.K28Z040.datum062.exponent Elkies28.K28Z040.datum063.exponent
    Elkies28.K28Z040.datum061.root Elkies28.K28Z040.datum062.root Elkies28.K28Z040.datum063.root
    87478 87479 87480
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum061 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum061 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum061 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87478, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum062 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum062 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum062 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87479, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum063 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum063 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum063 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87480, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148251) =
      [(87478, 2), (87479, 2), (87480, 2)])

/-- Fully split scalar CSR row 148252, above 1125571. -/
theorem row_148252 : ordinaryPi (FullData.A.row (148252 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1125571) := ⟨Elkies28.K28Z040.datum064.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148252 : Fin 149155) 1125571
    Elkies28.K28Z040.datum064.translatedRoot Elkies28.K28Z040.datum065.translatedRoot Elkies28.K28Z040.datum066.translatedRoot
    Elkies28.K28Z040.datum064.exponent Elkies28.K28Z040.datum065.exponent Elkies28.K28Z040.datum066.exponent
    Elkies28.K28Z040.datum064.root Elkies28.K28Z040.datum065.root Elkies28.K28Z040.datum066.root
    87481 87482 87483
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum064 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum064 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum064 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87481, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum065 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum065 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum065 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87482, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum066 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum066 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum066 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87483, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148252) =
      [(87481, 2), (87482, 2), (87483, 2)])

/-- Fully split scalar CSR row 148253, above 1125629. -/
theorem row_148253 : ordinaryPi (FullData.A.row (148253 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1125629) := ⟨Elkies28.K28Z040.datum068.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148253 : Fin 149155) 1125629
    Elkies28.K28Z040.datum068.translatedRoot Elkies28.K28Z040.datum069.translatedRoot Elkies28.K28Z040.datum070.translatedRoot
    Elkies28.K28Z040.datum068.exponent Elkies28.K28Z040.datum069.exponent Elkies28.K28Z040.datum070.exponent
    Elkies28.K28Z040.datum068.root Elkies28.K28Z040.datum069.root Elkies28.K28Z040.datum070.root
    87485 87486 87487
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum068 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum068 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum068 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87485, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum069 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum069 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum069 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87486, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum070 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum070 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum070 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87487, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148253) =
      [(87485, 2), (87486, 2), (87487, 2)])

/-- Fully split scalar CSR row 148254, above 1125653. -/
theorem row_148254 : ordinaryPi (FullData.A.row (148254 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1125653) := ⟨Elkies28.K28Z040.datum072.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148254 : Fin 149155) 1125653
    Elkies28.K28Z040.datum072.translatedRoot Elkies28.K28Z040.datum073.translatedRoot Elkies28.K28Z040.datum074.translatedRoot
    Elkies28.K28Z040.datum072.exponent Elkies28.K28Z040.datum073.exponent Elkies28.K28Z040.datum074.exponent
    Elkies28.K28Z040.datum072.root Elkies28.K28Z040.datum073.root Elkies28.K28Z040.datum074.root
    87489 87490 87491
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum072 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum072 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum072 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87489, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum073 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum073 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum073 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87490, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum074 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum074 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum074 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87491, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148254) =
      [(87489, 2), (87490, 2), (87491, 2)])

/-- Fully split scalar CSR row 148255, above 1125857. -/
theorem row_148255 : ordinaryPi (FullData.A.row (148255 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1125857) := ⟨Elkies28.K28Z040.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148255 : Fin 149155) 1125857
    Elkies28.K28Z040.datum084.translatedRoot Elkies28.K28Z040.datum085.translatedRoot Elkies28.K28Z040.datum086.translatedRoot
    Elkies28.K28Z040.datum084.exponent Elkies28.K28Z040.datum085.exponent Elkies28.K28Z040.datum086.exponent
    Elkies28.K28Z040.datum084.root Elkies28.K28Z040.datum085.root Elkies28.K28Z040.datum086.root
    87501 87502 87503
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum084 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum084 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum084 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87501, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum085 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum085 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum085 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87502, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum086 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum086 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum086 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87503, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148255) =
      [(87501, 2), (87502, 2), (87503, 2)])

/-- Fully split scalar CSR row 148256, above 1125899. -/
theorem row_148256 : ordinaryPi (FullData.A.row (148256 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1125899) := ⟨Elkies28.K28Z040.datum087.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148256 : Fin 149155) 1125899
    Elkies28.K28Z040.datum087.translatedRoot Elkies28.K28Z040.datum088.translatedRoot Elkies28.K28Z040.datum089.translatedRoot
    Elkies28.K28Z040.datum087.exponent Elkies28.K28Z040.datum088.exponent Elkies28.K28Z040.datum089.exponent
    Elkies28.K28Z040.datum087.root Elkies28.K28Z040.datum088.root Elkies28.K28Z040.datum089.root
    87504 87505 87506
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum087 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum087 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum087 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87504, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum088 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum088 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum088 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87505, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum089 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum089 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum089 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87506, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148256) =
      [(87504, 2), (87505, 2), (87506, 2)])

/-- Fully split scalar CSR row 148257, above 1126211. -/
theorem row_148257 : ordinaryPi (FullData.A.row (148257 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1126211) := ⟨Elkies28.K28Z040.datum097.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148257 : Fin 149155) 1126211
    Elkies28.K28Z040.datum097.translatedRoot Elkies28.K28Z040.datum098.translatedRoot Elkies28.K28Z040.datum099.translatedRoot
    Elkies28.K28Z040.datum097.exponent Elkies28.K28Z040.datum098.exponent Elkies28.K28Z040.datum099.exponent
    Elkies28.K28Z040.datum097.root Elkies28.K28Z040.datum098.root Elkies28.K28Z040.datum099.root
    87514 87515 87516
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum097 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum097 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum097 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87514, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum098 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum098 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum098 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87515, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum099 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum099 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum099 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87516, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148257) =
      [(87514, 2), (87515, 2), (87516, 2)])

/-- Fully split scalar CSR row 148258, above 1126357. -/
theorem row_148258 : ordinaryPi (FullData.A.row (148258 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1126357) := ⟨Elkies28.K28Z040.datum107.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148258 : Fin 149155) 1126357
    Elkies28.K28Z040.datum107.translatedRoot Elkies28.K28Z040.datum108.translatedRoot Elkies28.K28Z040.datum109.translatedRoot
    Elkies28.K28Z040.datum107.exponent Elkies28.K28Z040.datum108.exponent Elkies28.K28Z040.datum109.exponent
    Elkies28.K28Z040.datum107.root Elkies28.K28Z040.datum108.root Elkies28.K28Z040.datum109.root
    87524 87525 87526
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum107 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum107 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum107 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87524, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum108 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum108 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum108 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87525, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum109 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum109 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum109 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87526, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148258) =
      [(87524, 2), (87525, 2), (87526, 2)])

/-- Fully split scalar CSR row 148259, above 1126399. -/
theorem row_148259 : ordinaryPi (FullData.A.row (148259 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1126399) := ⟨Elkies28.K28Z040.datum112.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148259 : Fin 149155) 1126399
    Elkies28.K28Z040.datum112.translatedRoot Elkies28.K28Z040.datum113.translatedRoot Elkies28.K28Z040.datum114.translatedRoot
    Elkies28.K28Z040.datum112.exponent Elkies28.K28Z040.datum113.exponent Elkies28.K28Z040.datum114.exponent
    Elkies28.K28Z040.datum112.root Elkies28.K28Z040.datum113.root Elkies28.K28Z040.datum114.root
    87529 87530 87531
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum112 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum112 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum112 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87529, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum113 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum113 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum113 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87530, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum114 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum114 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum114 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87531, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148259) =
      [(87529, 2), (87530, 2), (87531, 2)])

/-- Fully split scalar CSR row 148260, above 1126421. -/
theorem row_148260 : ordinaryPi (FullData.A.row (148260 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1126421) := ⟨Elkies28.K28Z040.datum115.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148260 : Fin 149155) 1126421
    Elkies28.K28Z040.datum115.translatedRoot Elkies28.K28Z040.datum116.translatedRoot Elkies28.K28Z040.datum117.translatedRoot
    Elkies28.K28Z040.datum115.exponent Elkies28.K28Z040.datum116.exponent Elkies28.K28Z040.datum117.exponent
    Elkies28.K28Z040.datum115.root Elkies28.K28Z040.datum116.root Elkies28.K28Z040.datum117.root
    87532 87533 87534
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum115 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum115 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum115 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87532, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum116 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum116 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum116 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87533, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum117 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum117 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum117 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87534, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148260) =
      [(87532, 2), (87533, 2), (87534, 2)])

/-- Fully split scalar CSR row 148261, above 1126483. -/
theorem row_148261 : ordinaryPi (FullData.A.row (148261 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1126483) := ⟨Elkies28.K28Z040.datum119.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148261 : Fin 149155) 1126483
    Elkies28.K28Z040.datum119.translatedRoot Elkies28.K28Z040.datum120.translatedRoot Elkies28.K28Z040.datum121.translatedRoot
    Elkies28.K28Z040.datum119.exponent Elkies28.K28Z040.datum120.exponent Elkies28.K28Z040.datum121.exponent
    Elkies28.K28Z040.datum119.root Elkies28.K28Z040.datum120.root Elkies28.K28Z040.datum121.root
    87536 87537 87538
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum119 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum119 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum119 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87536, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum120 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum120 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum120 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87537, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum121 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum121 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum121 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87538, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148261) =
      [(87536, 2), (87537, 2), (87538, 2)])

/-- Fully split scalar CSR row 148262, above 1127033. -/
theorem row_148262 : ordinaryPi (FullData.A.row (148262 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1127033) := ⟨Elkies28.K28Z040.datum145.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148262 : Fin 149155) 1127033
    Elkies28.K28Z040.datum145.translatedRoot Elkies28.K28Z040.datum146.translatedRoot Elkies28.K28Z040.datum147.translatedRoot
    Elkies28.K28Z040.datum145.exponent Elkies28.K28Z040.datum146.exponent Elkies28.K28Z040.datum147.exponent
    Elkies28.K28Z040.datum145.root Elkies28.K28Z040.datum146.root Elkies28.K28Z040.datum147.root
    87562 87563 87564
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum145 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum145 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum145 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87562, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum146 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum146 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum146 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87563, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum147 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum147 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum147 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87564, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148262) =
      [(87562, 2), (87563, 2), (87564, 2)])

/-- Fully split scalar CSR row 148263, above 1127051. -/
theorem row_148263 : ordinaryPi (FullData.A.row (148263 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1127051) := ⟨Elkies28.K28Z040.datum148.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148263 : Fin 149155) 1127051
    Elkies28.K28Z040.datum148.translatedRoot Elkies28.K28Z040.datum149.translatedRoot Elkies28.K28Z040.datum150.translatedRoot
    Elkies28.K28Z040.datum148.exponent Elkies28.K28Z040.datum149.exponent Elkies28.K28Z040.datum150.exponent
    Elkies28.K28Z040.datum148.root Elkies28.K28Z040.datum149.root Elkies28.K28Z040.datum150.root
    87565 87566 87567
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum148 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum148 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum148 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87565, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum149 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum149 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum149 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87566, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum150 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum150 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum150 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87567, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148263) =
      [(87565, 2), (87566, 2), (87567, 2)])

/-- Fully split scalar CSR row 148264, above 1127183. -/
theorem row_148264 : ordinaryPi (FullData.A.row (148264 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1127183) := ⟨Elkies28.K28Z040.datum154.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148264 : Fin 149155) 1127183
    Elkies28.K28Z040.datum154.translatedRoot Elkies28.K28Z040.datum155.translatedRoot Elkies28.K28Z040.datum156.translatedRoot
    Elkies28.K28Z040.datum154.exponent Elkies28.K28Z040.datum155.exponent Elkies28.K28Z040.datum156.exponent
    Elkies28.K28Z040.datum154.root Elkies28.K28Z040.datum155.root Elkies28.K28Z040.datum156.root
    87571 87572 87573
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum154 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum154 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum154 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87571, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum155 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum155 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum155 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87572, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum156 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum156 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum156 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87573, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148264) =
      [(87571, 2), (87572, 2), (87573, 2)])

/-- Fully split scalar CSR row 148265, above 1127297. -/
theorem row_148265 : ordinaryPi (FullData.A.row (148265 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1127297) := ⟨Elkies28.K28Z040.datum162.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148265 : Fin 149155) 1127297
    Elkies28.K28Z040.datum162.translatedRoot Elkies28.K28Z040.datum163.translatedRoot Elkies28.K28Z040.datum164.translatedRoot
    Elkies28.K28Z040.datum162.exponent Elkies28.K28Z040.datum163.exponent Elkies28.K28Z040.datum164.exponent
    Elkies28.K28Z040.datum162.root Elkies28.K28Z040.datum163.root Elkies28.K28Z040.datum164.root
    87579 87580 87581
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum162 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum162 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum162 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87579, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum163 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum163 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum163 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87580, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum164 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum164 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum164 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87581, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148265) =
      [(87579, 2), (87580, 2), (87581, 2)])

/-- Fully split scalar CSR row 148266, above 1127407. -/
theorem row_148266 : ordinaryPi (FullData.A.row (148266 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1127407) := ⟨Elkies28.K28Z040.datum171.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148266 : Fin 149155) 1127407
    Elkies28.K28Z040.datum171.translatedRoot Elkies28.K28Z040.datum172.translatedRoot Elkies28.K28Z040.datum173.translatedRoot
    Elkies28.K28Z040.datum171.exponent Elkies28.K28Z040.datum172.exponent Elkies28.K28Z040.datum173.exponent
    Elkies28.K28Z040.datum171.root Elkies28.K28Z040.datum172.root Elkies28.K28Z040.datum173.root
    87588 87589 87590
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum171 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum171 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum171 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87588, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum172 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum172 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum172 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87589, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum173 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum173 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum173 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87590, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148266) =
      [(87588, 2), (87589, 2), (87590, 2)])

/-- Fully split scalar CSR row 148267, above 1127411. -/
theorem row_148267 : ordinaryPi (FullData.A.row (148267 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1127411) := ⟨Elkies28.K28Z040.datum174.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148267 : Fin 149155) 1127411
    Elkies28.K28Z040.datum174.translatedRoot Elkies28.K28Z040.datum175.translatedRoot Elkies28.K28Z040.datum176.translatedRoot
    Elkies28.K28Z040.datum174.exponent Elkies28.K28Z040.datum175.exponent Elkies28.K28Z040.datum176.exponent
    Elkies28.K28Z040.datum174.root Elkies28.K28Z040.datum175.root Elkies28.K28Z040.datum176.root
    87591 87592 87593
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum174 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum174 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum174 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87591, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum175 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum175 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum175 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87592, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum176 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum176 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum176 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87593, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148267) =
      [(87591, 2), (87592, 2), (87593, 2)])

/-- Fully split scalar CSR row 148268, above 1127443. -/
theorem row_148268 : ordinaryPi (FullData.A.row (148268 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1127443) := ⟨Elkies28.K28Z040.datum177.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148268 : Fin 149155) 1127443
    Elkies28.K28Z040.datum177.translatedRoot Elkies28.K28Z040.datum178.translatedRoot Elkies28.K28Z040.datum179.translatedRoot
    Elkies28.K28Z040.datum177.exponent Elkies28.K28Z040.datum178.exponent Elkies28.K28Z040.datum179.exponent
    Elkies28.K28Z040.datum177.root Elkies28.K28Z040.datum178.root Elkies28.K28Z040.datum179.root
    87594 87595 87596
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum177 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum177 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum177 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87594, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum178 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum178 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum178 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87595, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum179 ∈ Elkies28.K28C437.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum179 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum179 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87596, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148268) =
      [(87594, 2), (87595, 2), (87596, 2)])

/-- Fully split scalar CSR row 148269, above 1127531. -/
theorem row_148269 : ordinaryPi (FullData.A.row (148269 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1127531) := ⟨Elkies28.K28Z040.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148269 : Fin 149155) 1127531
    Elkies28.K28Z040.datum185.translatedRoot Elkies28.K28Z040.datum186.translatedRoot Elkies28.K28Z040.datum187.translatedRoot
    Elkies28.K28Z040.datum185.exponent Elkies28.K28Z040.datum186.exponent Elkies28.K28Z040.datum187.exponent
    Elkies28.K28Z040.datum185.root Elkies28.K28Z040.datum186.root Elkies28.K28Z040.datum187.root
    87602 87603 87604
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum185 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum185 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum185 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87602, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum186 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum186 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum186 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87603, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum187 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum187 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum187 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87604, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148269) =
      [(87602, 2), (87603, 2), (87604, 2)])

/-- Fully split scalar CSR row 148270, above 1127617. -/
theorem row_148270 : ordinaryPi (FullData.A.row (148270 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1127617) := ⟨Elkies28.K28Z040.datum190.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148270 : Fin 149155) 1127617
    Elkies28.K28Z040.datum190.translatedRoot Elkies28.K28Z040.datum191.translatedRoot Elkies28.K28Z040.datum192.translatedRoot
    Elkies28.K28Z040.datum190.exponent Elkies28.K28Z040.datum191.exponent Elkies28.K28Z040.datum192.exponent
    Elkies28.K28Z040.datum190.root Elkies28.K28Z040.datum191.root Elkies28.K28Z040.datum192.root
    87607 87608 87609
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum190 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum190 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum190 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87607, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum191 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum191 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum191 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87608, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum192 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum192 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum192 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87609, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148270) =
      [(87607, 2), (87608, 2), (87609, 2)])

/-- Fully split scalar CSR row 148271, above 1127683. -/
theorem row_148271 : ordinaryPi (FullData.A.row (148271 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1127683) := ⟨Elkies28.K28Z040.datum195.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148271 : Fin 149155) 1127683
    Elkies28.K28Z040.datum195.translatedRoot Elkies28.K28Z040.datum196.translatedRoot Elkies28.K28Z040.datum197.translatedRoot
    Elkies28.K28Z040.datum195.exponent Elkies28.K28Z040.datum196.exponent Elkies28.K28Z040.datum197.exponent
    Elkies28.K28Z040.datum195.root Elkies28.K28Z040.datum196.root Elkies28.K28Z040.datum197.root
    87612 87613 87614
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum195 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum195 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum195 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87612, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum196 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum196 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum196 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87613, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum197 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum197 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum197 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87614, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148271) =
      [(87612, 2), (87613, 2), (87614, 2)])

/-- Fully split scalar CSR row 148272, above 1127813. -/
theorem row_148272 : ordinaryPi (FullData.A.row (148272 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1127813) := ⟨Elkies28.K28Z040.datum204.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148272 : Fin 149155) 1127813
    Elkies28.K28Z040.datum204.translatedRoot Elkies28.K28Z040.datum205.translatedRoot Elkies28.K28Z040.datum206.translatedRoot
    Elkies28.K28Z040.datum204.exponent Elkies28.K28Z040.datum205.exponent Elkies28.K28Z040.datum206.exponent
    Elkies28.K28Z040.datum204.root Elkies28.K28Z040.datum205.root Elkies28.K28Z040.datum206.root
    87621 87622 87623
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum204 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum204 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum204 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87621, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum205 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum205 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum205 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87622, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum206 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum206 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum206 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87623, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148272) =
      [(87621, 2), (87622, 2), (87623, 2)])

/-- Fully split scalar CSR row 148273, above 1127891. -/
theorem row_148273 : ordinaryPi (FullData.A.row (148273 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1127891) := ⟨Elkies28.K28Z040.datum208.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148273 : Fin 149155) 1127891
    Elkies28.K28Z040.datum208.translatedRoot Elkies28.K28Z040.datum209.translatedRoot Elkies28.K28Z040.datum210.translatedRoot
    Elkies28.K28Z040.datum208.exponent Elkies28.K28Z040.datum209.exponent Elkies28.K28Z040.datum210.exponent
    Elkies28.K28Z040.datum208.root Elkies28.K28Z040.datum209.root Elkies28.K28Z040.datum210.root
    87625 87626 87627
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum208 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum208 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum208 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87625, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum209 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum209 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum209 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87626, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum210 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum210 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum210 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87627, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148273) =
      [(87625, 2), (87626, 2), (87627, 2)])

/-- Fully split scalar CSR row 148274, above 1127969. -/
theorem row_148274 : ordinaryPi (FullData.A.row (148274 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1127969) := ⟨Elkies28.K28Z040.datum213.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148274 : Fin 149155) 1127969
    Elkies28.K28Z040.datum213.translatedRoot Elkies28.K28Z040.datum214.translatedRoot Elkies28.K28Z040.datum215.translatedRoot
    Elkies28.K28Z040.datum213.exponent Elkies28.K28Z040.datum214.exponent Elkies28.K28Z040.datum215.exponent
    Elkies28.K28Z040.datum213.root Elkies28.K28Z040.datum214.root Elkies28.K28Z040.datum215.root
    87630 87631 87632
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum213 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum213 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum213 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87630, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum214 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum214 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum214 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87631, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum215 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum215 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum215 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87632, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148274) =
      [(87630, 2), (87631, 2), (87632, 2)])

/-- Fully split scalar CSR row 148275, above 1127993. -/
theorem row_148275 : ordinaryPi (FullData.A.row (148275 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1127993) := ⟨Elkies28.K28Z040.datum217.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148275 : Fin 149155) 1127993
    Elkies28.K28Z040.datum217.translatedRoot Elkies28.K28Z040.datum218.translatedRoot Elkies28.K28Z040.datum219.translatedRoot
    Elkies28.K28Z040.datum217.exponent Elkies28.K28Z040.datum218.exponent Elkies28.K28Z040.datum219.exponent
    Elkies28.K28Z040.datum217.root Elkies28.K28Z040.datum218.root Elkies28.K28Z040.datum219.root
    87634 87635 87636
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum217 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum217 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum217 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87634, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum218 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum218 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum218 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87635, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum219 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum219 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum219 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87636, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148275) =
      [(87634, 2), (87635, 2), (87636, 2)])

/-- Fully split scalar CSR row 148276, above 1128089. -/
theorem row_148276 : ordinaryPi (FullData.A.row (148276 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1128089) := ⟨Elkies28.K28Z040.datum221.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148276 : Fin 149155) 1128089
    Elkies28.K28Z040.datum221.translatedRoot Elkies28.K28Z040.datum222.translatedRoot Elkies28.K28Z040.datum223.translatedRoot
    Elkies28.K28Z040.datum221.exponent Elkies28.K28Z040.datum222.exponent Elkies28.K28Z040.datum223.exponent
    Elkies28.K28Z040.datum221.root Elkies28.K28Z040.datum222.root Elkies28.K28Z040.datum223.root
    87638 87639 87640
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum221 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum221 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum221 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87638, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum222 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum222 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum222 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87639, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum223 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum223 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum223 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87640, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148276) =
      [(87638, 2), (87639, 2), (87640, 2)])

/-- Fully split scalar CSR row 148277, above 1128091. -/
theorem row_148277 : ordinaryPi (FullData.A.row (148277 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1128091) := ⟨Elkies28.K28Z040.datum224.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148277 : Fin 149155) 1128091
    Elkies28.K28Z040.datum224.translatedRoot Elkies28.K28Z040.datum225.translatedRoot Elkies28.K28Z040.datum226.translatedRoot
    Elkies28.K28Z040.datum224.exponent Elkies28.K28Z040.datum225.exponent Elkies28.K28Z040.datum226.exponent
    Elkies28.K28Z040.datum224.root Elkies28.K28Z040.datum225.root Elkies28.K28Z040.datum226.root
    87641 87642 87643
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum224 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum224 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum224 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87641, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum225 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum225 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum225 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87642, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum226 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum226 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum226 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87643, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148277) =
      [(87641, 2), (87642, 2), (87643, 2)])

/-- Fully split scalar CSR row 148278, above 1128181. -/
theorem row_148278 : ordinaryPi (FullData.A.row (148278 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1128181) := ⟨Elkies28.K28Z040.datum231.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148278 : Fin 149155) 1128181
    Elkies28.K28Z040.datum231.translatedRoot Elkies28.K28Z040.datum232.translatedRoot Elkies28.K28Z040.datum233.translatedRoot
    Elkies28.K28Z040.datum231.exponent Elkies28.K28Z040.datum232.exponent Elkies28.K28Z040.datum233.exponent
    Elkies28.K28Z040.datum231.root Elkies28.K28Z040.datum232.root Elkies28.K28Z040.datum233.root
    87648 87649 87650
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum231 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum231 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum231 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87648, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum232 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum232 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum232 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87649, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum233 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum233 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum233 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87650, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148278) =
      [(87648, 2), (87649, 2), (87650, 2)])

/-- Fully split scalar CSR row 148279, above 1128313. -/
theorem row_148279 : ordinaryPi (FullData.A.row (148279 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1128313) := ⟨Elkies28.K28Z040.datum240.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148279 : Fin 149155) 1128313
    Elkies28.K28Z040.datum240.translatedRoot Elkies28.K28Z040.datum241.translatedRoot Elkies28.K28Z040.datum242.translatedRoot
    Elkies28.K28Z040.datum240.exponent Elkies28.K28Z040.datum241.exponent Elkies28.K28Z040.datum242.exponent
    Elkies28.K28Z040.datum240.root Elkies28.K28Z040.datum241.root Elkies28.K28Z040.datum242.root
    87657 87658 87659
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum240 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum240 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum240 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87657, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum241 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum241 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum241 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87658, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum242 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum242 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum242 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87659, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148279) =
      [(87657, 2), (87658, 2), (87659, 2)])

/-- Fully split scalar CSR row 148280, above 1128383. -/
theorem row_148280 : ordinaryPi (FullData.A.row (148280 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1128383) := ⟨Elkies28.K28Z040.datum245.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148280 : Fin 149155) 1128383
    Elkies28.K28Z040.datum245.translatedRoot Elkies28.K28Z040.datum246.translatedRoot Elkies28.K28Z040.datum247.translatedRoot
    Elkies28.K28Z040.datum245.exponent Elkies28.K28Z040.datum246.exponent Elkies28.K28Z040.datum247.exponent
    Elkies28.K28Z040.datum245.root Elkies28.K28Z040.datum246.root Elkies28.K28Z040.datum247.root
    87662 87663 87664
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum245 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum245 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum245 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87662, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum246 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum246 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum246 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87663, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum247 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum247 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum247 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87664, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148280) =
      [(87662, 2), (87663, 2), (87664, 2)])

/-- Fully split scalar CSR row 148281, above 1128503. -/
theorem row_148281 : ordinaryPi (FullData.A.row (148281 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1128503) := ⟨Elkies28.K28Z040.datum253.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148281 : Fin 149155) 1128503
    Elkies28.K28Z040.datum253.translatedRoot Elkies28.K28Z040.datum254.translatedRoot Elkies28.K28Z040.datum255.translatedRoot
    Elkies28.K28Z040.datum253.exponent Elkies28.K28Z040.datum254.exponent Elkies28.K28Z040.datum255.exponent
    Elkies28.K28Z040.datum253.root Elkies28.K28Z040.datum254.root Elkies28.K28Z040.datum255.root
    87670 87671 87672
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum253 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum253 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum253 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87670, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum254 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum254 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum254 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87671, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum255 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum255 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum255 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87672, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148281) =
      [(87670, 2), (87671, 2), (87672, 2)])

/-- Fully split scalar CSR row 148282, above 1128599. -/
theorem row_148282 : ordinaryPi (FullData.A.row (148282 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1128599) := ⟨Elkies28.K28Z040.datum261.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148282 : Fin 149155) 1128599
    Elkies28.K28Z040.datum261.translatedRoot Elkies28.K28Z040.datum262.translatedRoot Elkies28.K28Z040.datum263.translatedRoot
    Elkies28.K28Z040.datum261.exponent Elkies28.K28Z040.datum262.exponent Elkies28.K28Z040.datum263.exponent
    Elkies28.K28Z040.datum261.root Elkies28.K28Z040.datum262.root Elkies28.K28Z040.datum263.root
    87678 87679 87680
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum261 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum261 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum261 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87678, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum262 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum262 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum262 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87679, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum263 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum263 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum263 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87680, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148282) =
      [(87678, 2), (87679, 2), (87680, 2)])

/-- Fully split scalar CSR row 148283, above 1128623. -/
theorem row_148283 : ordinaryPi (FullData.A.row (148283 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1128623) := ⟨Elkies28.K28Z040.datum265.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148283 : Fin 149155) 1128623
    Elkies28.K28Z040.datum265.translatedRoot Elkies28.K28Z040.datum266.translatedRoot Elkies28.K28Z040.datum267.translatedRoot
    Elkies28.K28Z040.datum265.exponent Elkies28.K28Z040.datum266.exponent Elkies28.K28Z040.datum267.exponent
    Elkies28.K28Z040.datum265.root Elkies28.K28Z040.datum266.root Elkies28.K28Z040.datum267.root
    87682 87683 87684
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum265 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum265 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum265 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87682, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum266 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum266 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum266 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87683, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum267 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum267 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum267 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87684, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148283) =
      [(87682, 2), (87683, 2), (87684, 2)])

/-- Fully split scalar CSR row 148284, above 1128641. -/
theorem row_148284 : ordinaryPi (FullData.A.row (148284 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1128641) := ⟨Elkies28.K28Z040.datum268.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148284 : Fin 149155) 1128641
    Elkies28.K28Z040.datum268.translatedRoot Elkies28.K28Z040.datum269.translatedRoot Elkies28.K28Z040.datum270.translatedRoot
    Elkies28.K28Z040.datum268.exponent Elkies28.K28Z040.datum269.exponent Elkies28.K28Z040.datum270.exponent
    Elkies28.K28Z040.datum268.root Elkies28.K28Z040.datum269.root Elkies28.K28Z040.datum270.root
    87685 87686 87687
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum268 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum268 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum268 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87685, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum269 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum269 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum269 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87686, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum270 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum270 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum270 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87687, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148284) =
      [(87685, 2), (87686, 2), (87687, 2)])

/-- Fully split scalar CSR row 148285, above 1128703. -/
theorem row_148285 : ordinaryPi (FullData.A.row (148285 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1128703) := ⟨Elkies28.K28Z040.datum272.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148285 : Fin 149155) 1128703
    Elkies28.K28Z040.datum272.translatedRoot Elkies28.K28Z040.datum273.translatedRoot Elkies28.K28Z040.datum274.translatedRoot
    Elkies28.K28Z040.datum272.exponent Elkies28.K28Z040.datum273.exponent Elkies28.K28Z040.datum274.exponent
    Elkies28.K28Z040.datum272.root Elkies28.K28Z040.datum273.root Elkies28.K28Z040.datum274.root
    87689 87690 87691
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum272 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum272 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum272 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87689, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum273 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum273 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum273 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87690, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum274 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum274 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum274 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87691, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148285) =
      [(87689, 2), (87690, 2), (87691, 2)])

/-- Fully split scalar CSR row 148286, above 1128727. -/
theorem row_148286 : ordinaryPi (FullData.A.row (148286 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1128727) := ⟨Elkies28.K28Z040.datum275.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148286 : Fin 149155) 1128727
    Elkies28.K28Z040.datum275.translatedRoot Elkies28.K28Z040.datum276.translatedRoot Elkies28.K28Z040.datum277.translatedRoot
    Elkies28.K28Z040.datum275.exponent Elkies28.K28Z040.datum276.exponent Elkies28.K28Z040.datum277.exponent
    Elkies28.K28Z040.datum275.root Elkies28.K28Z040.datum276.root Elkies28.K28Z040.datum277.root
    87692 87693 87694
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum275 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum275 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum275 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87692, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum276 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum276 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum276 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87693, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum277 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum277 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum277 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87694, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148286) =
      [(87692, 2), (87693, 2), (87694, 2)])

/-- Fully split scalar CSR row 148287, above 1128731. -/
theorem row_148287 : ordinaryPi (FullData.A.row (148287 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1128731) := ⟨Elkies28.K28Z040.datum278.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148287 : Fin 149155) 1128731
    Elkies28.K28Z040.datum278.translatedRoot Elkies28.K28Z040.datum279.translatedRoot Elkies28.K28Z040.datum280.translatedRoot
    Elkies28.K28Z040.datum278.exponent Elkies28.K28Z040.datum279.exponent Elkies28.K28Z040.datum280.exponent
    Elkies28.K28Z040.datum278.root Elkies28.K28Z040.datum279.root Elkies28.K28Z040.datum280.root
    87695 87696 87697
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum278 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum278 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum278 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87695, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum279 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum279 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum279 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87696, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum280 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum280 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum280 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87697, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148287) =
      [(87695, 2), (87696, 2), (87697, 2)])

/-- Fully split scalar CSR row 148288, above 1128769. -/
theorem row_148288 : ordinaryPi (FullData.A.row (148288 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1128769) := ⟨Elkies28.K28Z040.datum281.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148288 : Fin 149155) 1128769
    Elkies28.K28Z040.datum281.translatedRoot Elkies28.K28Z040.datum282.translatedRoot Elkies28.K28Z040.datum283.translatedRoot
    Elkies28.K28Z040.datum281.exponent Elkies28.K28Z040.datum282.exponent Elkies28.K28Z040.datum283.exponent
    Elkies28.K28Z040.datum281.root Elkies28.K28Z040.datum282.root Elkies28.K28Z040.datum283.root
    87698 87699 87700
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum281 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum281 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum281 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87698, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum282 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum282 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum282 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87699, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum283 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum283 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum283 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87700, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148288) =
      [(87698, 2), (87699, 2), (87700, 2)])

/-- Fully split scalar CSR row 148289, above 1128931. -/
theorem row_148289 : ordinaryPi (FullData.A.row (148289 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1128931) := ⟨Elkies28.K28Z040.datum291.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148289 : Fin 149155) 1128931
    Elkies28.K28Z040.datum291.translatedRoot Elkies28.K28Z040.datum292.translatedRoot Elkies28.K28Z040.datum293.translatedRoot
    Elkies28.K28Z040.datum291.exponent Elkies28.K28Z040.datum292.exponent Elkies28.K28Z040.datum293.exponent
    Elkies28.K28Z040.datum291.root Elkies28.K28Z040.datum292.root Elkies28.K28Z040.datum293.root
    87708 87709 87710
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum291 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum291 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum291 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87708, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum292 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum292 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum292 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87709, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum293 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum293 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum293 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87710, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148289) =
      [(87708, 2), (87709, 2), (87710, 2)])

/-- Fully split scalar CSR row 148290, above 1128977. -/
theorem row_148290 : ordinaryPi (FullData.A.row (148290 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1128977) := ⟨Elkies28.K28Z040.datum297.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148290 : Fin 149155) 1128977
    Elkies28.K28Z040.datum297.translatedRoot Elkies28.K28Z040.datum298.translatedRoot Elkies28.K28Z040.datum299.translatedRoot
    Elkies28.K28Z040.datum297.exponent Elkies28.K28Z040.datum298.exponent Elkies28.K28Z040.datum299.exponent
    Elkies28.K28Z040.datum297.root Elkies28.K28Z040.datum298.root Elkies28.K28Z040.datum299.root
    87714 87715 87716
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum297 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum297 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum297 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87714, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum298 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum298 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum298 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87715, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum299 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum299 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum299 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87716, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148290) =
      [(87714, 2), (87715, 2), (87716, 2)])

/-- Fully split scalar CSR row 148291, above 1129013. -/
theorem row_148291 : ordinaryPi (FullData.A.row (148291 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1129013) := ⟨Elkies28.K28Z040.datum300.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148291 : Fin 149155) 1129013
    Elkies28.K28Z040.datum300.translatedRoot Elkies28.K28Z040.datum301.translatedRoot Elkies28.K28Z040.datum302.translatedRoot
    Elkies28.K28Z040.datum300.exponent Elkies28.K28Z040.datum301.exponent Elkies28.K28Z040.datum302.exponent
    Elkies28.K28Z040.datum300.root Elkies28.K28Z040.datum301.root Elkies28.K28Z040.datum302.root
    87717 87718 87719
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum300 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum300 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum300 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87717, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum301 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum301 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum301 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87718, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum302 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum302 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum302 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87719, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148291) =
      [(87717, 2), (87718, 2), (87719, 2)])

/-- Fully split scalar CSR row 148292, above 1129033. -/
theorem row_148292 : ordinaryPi (FullData.A.row (148292 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1129033) := ⟨Elkies28.K28Z040.datum304.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148292 : Fin 149155) 1129033
    Elkies28.K28Z040.datum304.translatedRoot Elkies28.K28Z040.datum305.translatedRoot Elkies28.K28Z040.datum306.translatedRoot
    Elkies28.K28Z040.datum304.exponent Elkies28.K28Z040.datum305.exponent Elkies28.K28Z040.datum306.exponent
    Elkies28.K28Z040.datum304.root Elkies28.K28Z040.datum305.root Elkies28.K28Z040.datum306.root
    87721 87722 87723
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum304 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum304 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum304 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87721, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum305 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum305 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum305 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87722, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum306 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum306 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum306 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87723, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148292) =
      [(87721, 2), (87722, 2), (87723, 2)])

/-- Fully split scalar CSR row 148293, above 1129109. -/
theorem row_148293 : ordinaryPi (FullData.A.row (148293 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1129109) := ⟨Elkies28.K28Z040.datum309.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148293 : Fin 149155) 1129109
    Elkies28.K28Z040.datum309.translatedRoot Elkies28.K28Z040.datum310.translatedRoot Elkies28.K28Z040.datum311.translatedRoot
    Elkies28.K28Z040.datum309.exponent Elkies28.K28Z040.datum310.exponent Elkies28.K28Z040.datum311.exponent
    Elkies28.K28Z040.datum309.root Elkies28.K28Z040.datum310.root Elkies28.K28Z040.datum311.root
    87726 87727 87728
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum309 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum309 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum309 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87726, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum310 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum310 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum310 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87727, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum311 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum311 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum311 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87728, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148293) =
      [(87726, 2), (87727, 2), (87728, 2)])

/-- Fully split scalar CSR row 148294, above 1129253. -/
theorem row_148294 : ordinaryPi (FullData.A.row (148294 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1129253) := ⟨Elkies28.K28Z040.datum317.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148294 : Fin 149155) 1129253
    Elkies28.K28Z040.datum317.translatedRoot Elkies28.K28Z040.datum318.translatedRoot Elkies28.K28Z040.datum319.translatedRoot
    Elkies28.K28Z040.datum317.exponent Elkies28.K28Z040.datum318.exponent Elkies28.K28Z040.datum319.exponent
    Elkies28.K28Z040.datum317.root Elkies28.K28Z040.datum318.root Elkies28.K28Z040.datum319.root
    87734 87735 87736
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum317 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum317 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum317 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87734, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum318 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum318 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum318 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87735, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum319 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum319 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum319 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87736, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148294) =
      [(87734, 2), (87735, 2), (87736, 2)])

/-- Fully split scalar CSR row 148295, above 1129283. -/
theorem row_148295 : ordinaryPi (FullData.A.row (148295 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1129283) := ⟨Elkies28.K28Z040.datum320.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148295 : Fin 149155) 1129283
    Elkies28.K28Z040.datum320.translatedRoot Elkies28.K28Z040.datum321.translatedRoot Elkies28.K28Z040.datum322.translatedRoot
    Elkies28.K28Z040.datum320.exponent Elkies28.K28Z040.datum321.exponent Elkies28.K28Z040.datum322.exponent
    Elkies28.K28Z040.datum320.root Elkies28.K28Z040.datum321.root Elkies28.K28Z040.datum322.root
    87737 87738 87739
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum320 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum320 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum320 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87737, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum321 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum321 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum321 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87738, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum322 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum322 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum322 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87739, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148295) =
      [(87737, 2), (87738, 2), (87739, 2)])

/-- Fully split scalar CSR row 148296, above 1129343. -/
theorem row_148296 : ordinaryPi (FullData.A.row (148296 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1129343) := ⟨Elkies28.K28Z040.datum325.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148296 : Fin 149155) 1129343
    Elkies28.K28Z040.datum325.translatedRoot Elkies28.K28Z040.datum326.translatedRoot Elkies28.K28Z040.datum327.translatedRoot
    Elkies28.K28Z040.datum325.exponent Elkies28.K28Z040.datum326.exponent Elkies28.K28Z040.datum327.exponent
    Elkies28.K28Z040.datum325.root Elkies28.K28Z040.datum326.root Elkies28.K28Z040.datum327.root
    87742 87743 87744
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum325 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum325 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum325 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87742, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum326 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum326 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum326 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87743, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum327 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum327 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum327 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87744, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148296) =
      [(87742, 2), (87743, 2), (87744, 2)])

/-- Fully split scalar CSR row 148297, above 1129441. -/
theorem row_148297 : ordinaryPi (FullData.A.row (148297 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1129441) := ⟨Elkies28.K28Z040.datum332.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148297 : Fin 149155) 1129441
    Elkies28.K28Z040.datum332.translatedRoot Elkies28.K28Z040.datum333.translatedRoot Elkies28.K28Z040.datum334.translatedRoot
    Elkies28.K28Z040.datum332.exponent Elkies28.K28Z040.datum333.exponent Elkies28.K28Z040.datum334.exponent
    Elkies28.K28Z040.datum332.root Elkies28.K28Z040.datum333.root Elkies28.K28Z040.datum334.root
    87749 87750 87751
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum332 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum332 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum332 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87749, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum333 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum333 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum333 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87750, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum334 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum334 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum334 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87751, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148297) =
      [(87749, 2), (87750, 2), (87751, 2)])

/-- Fully split scalar CSR row 148298, above 1129571. -/
theorem row_148298 : ordinaryPi (FullData.A.row (148298 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1129571) := ⟨Elkies28.K28Z040.datum341.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148298 : Fin 149155) 1129571
    Elkies28.K28Z040.datum341.translatedRoot Elkies28.K28Z040.datum342.translatedRoot Elkies28.K28Z040.datum343.translatedRoot
    Elkies28.K28Z040.datum341.exponent Elkies28.K28Z040.datum342.exponent Elkies28.K28Z040.datum343.exponent
    Elkies28.K28Z040.datum341.root Elkies28.K28Z040.datum342.root Elkies28.K28Z040.datum343.root
    87758 87759 87760
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum341 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum341 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum341 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87758, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum342 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum342 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum342 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87759, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum343 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum343 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum343 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87760, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148298) =
      [(87758, 2), (87759, 2), (87760, 2)])

/-- Fully split scalar CSR row 148299, above 1129619. -/
theorem row_148299 : ordinaryPi (FullData.A.row (148299 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1129619) := ⟨Elkies28.K28Z040.datum346.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148299 : Fin 149155) 1129619
    Elkies28.K28Z040.datum346.translatedRoot Elkies28.K28Z040.datum347.translatedRoot Elkies28.K28Z040.datum348.translatedRoot
    Elkies28.K28Z040.datum346.exponent Elkies28.K28Z040.datum347.exponent Elkies28.K28Z040.datum348.exponent
    Elkies28.K28Z040.datum346.root Elkies28.K28Z040.datum347.root Elkies28.K28Z040.datum348.root
    87763 87764 87765
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum346 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum346 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum346 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87763, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum347 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum347 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum347 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87764, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum348 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum348 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum348 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87765, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148299) =
      [(87763, 2), (87764, 2), (87765, 2)])

/-- Fully split scalar CSR row 148300, above 1129847. -/
theorem row_148300 : ordinaryPi (FullData.A.row (148300 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1129847) := ⟨Elkies28.K28Z040.datum360.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148300 : Fin 149155) 1129847
    Elkies28.K28Z040.datum360.translatedRoot Elkies28.K28Z040.datum361.translatedRoot Elkies28.K28Z040.datum362.translatedRoot
    Elkies28.K28Z040.datum360.exponent Elkies28.K28Z040.datum361.exponent Elkies28.K28Z040.datum362.exponent
    Elkies28.K28Z040.datum360.root Elkies28.K28Z040.datum361.root Elkies28.K28Z040.datum362.root
    87777 87778 87779
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum360 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum360 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum360 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87777, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum361 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum361 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum361 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87778, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum362 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum362 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum362 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87779, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148300) =
      [(87777, 2), (87778, 2), (87779, 2)])

/-- Fully split scalar CSR row 148301, above 1129859. -/
theorem row_148301 : ordinaryPi (FullData.A.row (148301 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1129859) := ⟨Elkies28.K28Z040.datum364.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148301 : Fin 149155) 1129859
    Elkies28.K28Z040.datum364.translatedRoot Elkies28.K28Z040.datum365.translatedRoot Elkies28.K28Z040.datum366.translatedRoot
    Elkies28.K28Z040.datum364.exponent Elkies28.K28Z040.datum365.exponent Elkies28.K28Z040.datum366.exponent
    Elkies28.K28Z040.datum364.root Elkies28.K28Z040.datum365.root Elkies28.K28Z040.datum366.root
    87781 87782 87783
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum364 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum364 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum364 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87781, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum365 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum365 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum365 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87782, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum366 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum366 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum366 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87783, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148301) =
      [(87781, 2), (87782, 2), (87783, 2)])

/-- Fully split scalar CSR row 148302, above 1129861. -/
theorem row_148302 : ordinaryPi (FullData.A.row (148302 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1129861) := ⟨Elkies28.K28Z040.datum367.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148302 : Fin 149155) 1129861
    Elkies28.K28Z040.datum367.translatedRoot Elkies28.K28Z040.datum368.translatedRoot Elkies28.K28Z040.datum369.translatedRoot
    Elkies28.K28Z040.datum367.exponent Elkies28.K28Z040.datum368.exponent Elkies28.K28Z040.datum369.exponent
    Elkies28.K28Z040.datum367.root Elkies28.K28Z040.datum368.root Elkies28.K28Z040.datum369.root
    87784 87785 87786
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum367 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum367 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum367 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87784, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum368 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum368 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum368 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87785, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum369 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum369 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum369 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87786, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148302) =
      [(87784, 2), (87785, 2), (87786, 2)])

/-- Fully split scalar CSR row 148303, above 1129957. -/
theorem row_148303 : ordinaryPi (FullData.A.row (148303 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1129957) := ⟨Elkies28.K28Z040.datum372.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148303 : Fin 149155) 1129957
    Elkies28.K28Z040.datum372.translatedRoot Elkies28.K28Z040.datum373.translatedRoot Elkies28.K28Z040.datum374.translatedRoot
    Elkies28.K28Z040.datum372.exponent Elkies28.K28Z040.datum373.exponent Elkies28.K28Z040.datum374.exponent
    Elkies28.K28Z040.datum372.root Elkies28.K28Z040.datum373.root Elkies28.K28Z040.datum374.root
    87789 87790 87791
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum372 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum372 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum372 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87789, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum373 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum373 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum373 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87790, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum374 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum374 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum374 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87791, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148303) =
      [(87789, 2), (87790, 2), (87791, 2)])

/-- Fully split scalar CSR row 148304, above 1130099. -/
theorem row_148304 : ordinaryPi (FullData.A.row (148304 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1130099) := ⟨Elkies28.K28Z040.datum382.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148304 : Fin 149155) 1130099
    Elkies28.K28Z040.datum382.translatedRoot Elkies28.K28Z040.datum383.translatedRoot Elkies28.K28Z040.datum384.translatedRoot
    Elkies28.K28Z040.datum382.exponent Elkies28.K28Z040.datum383.exponent Elkies28.K28Z040.datum384.exponent
    Elkies28.K28Z040.datum382.root Elkies28.K28Z040.datum383.root Elkies28.K28Z040.datum384.root
    87799 87800 87801
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum382 ∈ Elkies28.K28C438.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum382 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum382 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87799, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum383 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum383 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum383 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87800, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum384 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum384 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum384 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87801, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148304) =
      [(87799, 2), (87800, 2), (87801, 2)])

/-- Fully split scalar CSR row 148305, above 1130131. -/
theorem row_148305 : ordinaryPi (FullData.A.row (148305 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1130131) := ⟨Elkies28.K28Z040.datum386.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148305 : Fin 149155) 1130131
    Elkies28.K28Z040.datum386.translatedRoot Elkies28.K28Z040.datum387.translatedRoot Elkies28.K28Z040.datum388.translatedRoot
    Elkies28.K28Z040.datum386.exponent Elkies28.K28Z040.datum387.exponent Elkies28.K28Z040.datum388.exponent
    Elkies28.K28Z040.datum386.root Elkies28.K28Z040.datum387.root Elkies28.K28Z040.datum388.root
    87803 87804 87805
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum386 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum386 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum386 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87803, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum387 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum387 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum387 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87804, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum388 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum388 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum388 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87805, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148305) =
      [(87803, 2), (87804, 2), (87805, 2)])

/-- Fully split scalar CSR row 148306, above 1130251. -/
theorem row_148306 : ordinaryPi (FullData.A.row (148306 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1130251) := ⟨Elkies28.K28Z040.datum389.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148306 : Fin 149155) 1130251
    Elkies28.K28Z040.datum389.translatedRoot Elkies28.K28Z040.datum390.translatedRoot Elkies28.K28Z040.datum391.translatedRoot
    Elkies28.K28Z040.datum389.exponent Elkies28.K28Z040.datum390.exponent Elkies28.K28Z040.datum391.exponent
    Elkies28.K28Z040.datum389.root Elkies28.K28Z040.datum390.root Elkies28.K28Z040.datum391.root
    87806 87807 87808
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum389 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum389 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum389 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87806, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum390 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum390 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum390 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87807, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum391 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum391 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum391 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87808, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148306) =
      [(87806, 2), (87807, 2), (87808, 2)])

/-- Fully split scalar CSR row 148307, above 1130431. -/
theorem row_148307 : ordinaryPi (FullData.A.row (148307 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1130431) := ⟨Elkies28.K28Z040.datum400.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148307 : Fin 149155) 1130431
    Elkies28.K28Z040.datum400.translatedRoot Elkies28.K28Z040.datum401.translatedRoot Elkies28.K28Z040.datum402.translatedRoot
    Elkies28.K28Z040.datum400.exponent Elkies28.K28Z040.datum401.exponent Elkies28.K28Z040.datum402.exponent
    Elkies28.K28Z040.datum400.root Elkies28.K28Z040.datum401.root Elkies28.K28Z040.datum402.root
    87817 87818 87819
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum400 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum400 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum400 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum400 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum400 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87817, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum401 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum401 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum401 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum401 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum401 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87818, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum402 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum402 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum402 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum402 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum402 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87819, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148307) =
      [(87817, 2), (87818, 2), (87819, 2)])

/-- Fully split scalar CSR row 148308, above 1130497. -/
theorem row_148308 : ordinaryPi (FullData.A.row (148308 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1130497) := ⟨Elkies28.K28Z040.datum403.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148308 : Fin 149155) 1130497
    Elkies28.K28Z040.datum403.translatedRoot Elkies28.K28Z040.datum404.translatedRoot Elkies28.K28Z040.datum405.translatedRoot
    Elkies28.K28Z040.datum403.exponent Elkies28.K28Z040.datum404.exponent Elkies28.K28Z040.datum405.exponent
    Elkies28.K28Z040.datum403.root Elkies28.K28Z040.datum404.root Elkies28.K28Z040.datum405.root
    87820 87821 87822
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum403 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum403 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum403 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum403 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum403 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87820, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum404 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum404 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum404 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum404 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum404 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87821, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum405 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum405 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum405 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum405 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum405 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87822, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148308) =
      [(87820, 2), (87821, 2), (87822, 2)])

/-- Fully split scalar CSR row 148309, above 1130621. -/
theorem row_148309 : ordinaryPi (FullData.A.row (148309 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1130621) := ⟨Elkies28.K28Z040.datum410.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148309 : Fin 149155) 1130621
    Elkies28.K28Z040.datum410.translatedRoot Elkies28.K28Z040.datum411.translatedRoot Elkies28.K28Z040.datum412.translatedRoot
    Elkies28.K28Z040.datum410.exponent Elkies28.K28Z040.datum411.exponent Elkies28.K28Z040.datum412.exponent
    Elkies28.K28Z040.datum410.root Elkies28.K28Z040.datum411.root Elkies28.K28Z040.datum412.root
    87827 87828 87829
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum410 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum410 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum410 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum410 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum410 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87827, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum411 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum411 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum411 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum411 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum411 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87828, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum412 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum412 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum412 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum412 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum412 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87829, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148309) =
      [(87827, 2), (87828, 2), (87829, 2)])

/-- Fully split scalar CSR row 148310, above 1130639. -/
theorem row_148310 : ordinaryPi (FullData.A.row (148310 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1130639) := ⟨Elkies28.K28Z040.datum415.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148310 : Fin 149155) 1130639
    Elkies28.K28Z040.datum415.translatedRoot Elkies28.K28Z040.datum416.translatedRoot Elkies28.K28Z040.datum417.translatedRoot
    Elkies28.K28Z040.datum415.exponent Elkies28.K28Z040.datum416.exponent Elkies28.K28Z040.datum417.exponent
    Elkies28.K28Z040.datum415.root Elkies28.K28Z040.datum416.root Elkies28.K28Z040.datum417.root
    87832 87833 87834
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum415 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum415 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum415 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum415 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum415 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87832, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum416 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum416 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum416 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum416 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum416 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum417 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum417 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum417 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum417 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum417 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87834, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148310) =
      [(87832, 2), (87833, 2), (87834, 2)])

/-- Fully split scalar CSR row 148311, above 1130641. -/
theorem row_148311 : ordinaryPi (FullData.A.row (148311 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1130641) := ⟨Elkies28.K28Z040.datum418.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148311 : Fin 149155) 1130641
    Elkies28.K28Z040.datum418.translatedRoot Elkies28.K28Z040.datum419.translatedRoot Elkies28.K28Z040.datum420.translatedRoot
    Elkies28.K28Z040.datum418.exponent Elkies28.K28Z040.datum419.exponent Elkies28.K28Z040.datum420.exponent
    Elkies28.K28Z040.datum418.root Elkies28.K28Z040.datum419.root Elkies28.K28Z040.datum420.root
    87835 87836 87837
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum418 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum418 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum418 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum418 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum418 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87835, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum419 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum419 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum419 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum419 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum419 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87836, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum420 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum420 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum420 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum420 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum420 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87837, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148311) =
      [(87835, 2), (87836, 2), (87837, 2)])

/-- Fully split scalar CSR row 148312, above 1130693. -/
theorem row_148312 : ordinaryPi (FullData.A.row (148312 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1130693) := ⟨Elkies28.K28Z040.datum422.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148312 : Fin 149155) 1130693
    Elkies28.K28Z040.datum422.translatedRoot Elkies28.K28Z040.datum423.translatedRoot Elkies28.K28Z040.datum424.translatedRoot
    Elkies28.K28Z040.datum422.exponent Elkies28.K28Z040.datum423.exponent Elkies28.K28Z040.datum424.exponent
    Elkies28.K28Z040.datum422.root Elkies28.K28Z040.datum423.root Elkies28.K28Z040.datum424.root
    87839 87840 87841
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum422 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum422 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum422 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum422 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum422 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87839, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum423 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum423 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum423 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum423 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum423 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87840, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum424 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum424 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum424 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum424 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum424 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87841, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148312) =
      [(87839, 2), (87840, 2), (87841, 2)])

/-- Fully split scalar CSR row 148313, above 1130699. -/
theorem row_148313 : ordinaryPi (FullData.A.row (148313 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1130699) := ⟨Elkies28.K28Z040.datum425.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148313 : Fin 149155) 1130699
    Elkies28.K28Z040.datum425.translatedRoot Elkies28.K28Z040.datum426.translatedRoot Elkies28.K28Z040.datum427.translatedRoot
    Elkies28.K28Z040.datum425.exponent Elkies28.K28Z040.datum426.exponent Elkies28.K28Z040.datum427.exponent
    Elkies28.K28Z040.datum425.root Elkies28.K28Z040.datum426.root Elkies28.K28Z040.datum427.root
    87842 87843 87844
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum425 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum425 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum425 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum425 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum425 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87842, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum426 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum426 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum426 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum426 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum426 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87843, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum427 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum427 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum427 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum427 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum427 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87844, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148313) =
      [(87842, 2), (87843, 2), (87844, 2)])

/-- Fully split scalar CSR row 148314, above 1130807. -/
theorem row_148314 : ordinaryPi (FullData.A.row (148314 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1130807) := ⟨Elkies28.K28Z040.datum432.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148314 : Fin 149155) 1130807
    Elkies28.K28Z040.datum432.translatedRoot Elkies28.K28Z040.datum433.translatedRoot Elkies28.K28Z040.datum434.translatedRoot
    Elkies28.K28Z040.datum432.exponent Elkies28.K28Z040.datum433.exponent Elkies28.K28Z040.datum434.exponent
    Elkies28.K28Z040.datum432.root Elkies28.K28Z040.datum433.root Elkies28.K28Z040.datum434.root
    87849 87850 87851
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum432 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum432 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum432 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum432 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum432 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum433 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum433 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum433 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum433 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum433 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87850, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum434 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum434 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum434 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum434 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum434 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87851, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148314) =
      [(87849, 2), (87850, 2), (87851, 2)])

/-- Fully split scalar CSR row 148315, above 1130809. -/
theorem row_148315 : ordinaryPi (FullData.A.row (148315 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1130809) := ⟨Elkies28.K28Z040.datum435.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148315 : Fin 149155) 1130809
    Elkies28.K28Z040.datum435.translatedRoot Elkies28.K28Z040.datum436.translatedRoot Elkies28.K28Z040.datum437.translatedRoot
    Elkies28.K28Z040.datum435.exponent Elkies28.K28Z040.datum436.exponent Elkies28.K28Z040.datum437.exponent
    Elkies28.K28Z040.datum435.root Elkies28.K28Z040.datum436.root Elkies28.K28Z040.datum437.root
    87852 87853 87854
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum435 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum435 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum435 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum435 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum435 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87852, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum436 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum436 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum436 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum436 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum436 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87853, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum437 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum437 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum437 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum437 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum437 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87854, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148315) =
      [(87852, 2), (87853, 2), (87854, 2)])

/-- Fully split scalar CSR row 148316, above 1130929. -/
theorem row_148316 : ordinaryPi (FullData.A.row (148316 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1130929) := ⟨Elkies28.K28Z040.datum442.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148316 : Fin 149155) 1130929
    Elkies28.K28Z040.datum442.translatedRoot Elkies28.K28Z040.datum443.translatedRoot Elkies28.K28Z040.datum444.translatedRoot
    Elkies28.K28Z040.datum442.exponent Elkies28.K28Z040.datum443.exponent Elkies28.K28Z040.datum444.exponent
    Elkies28.K28Z040.datum442.root Elkies28.K28Z040.datum443.root Elkies28.K28Z040.datum444.root
    87859 87860 87861
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum442 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum442 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum442 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum442 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum442 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87859, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum443 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum443 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum443 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum443 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum443 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87860, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum444 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum444 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum444 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum444 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum444 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87861, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148316) =
      [(87859, 2), (87860, 2), (87861, 2)])

/-- Fully split scalar CSR row 148317, above 1130981. -/
theorem row_148317 : ordinaryPi (FullData.A.row (148317 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1130981) := ⟨Elkies28.K28Z040.datum447.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148317 : Fin 149155) 1130981
    Elkies28.K28Z040.datum447.translatedRoot Elkies28.K28Z040.datum448.translatedRoot Elkies28.K28Z040.datum449.translatedRoot
    Elkies28.K28Z040.datum447.exponent Elkies28.K28Z040.datum448.exponent Elkies28.K28Z040.datum449.exponent
    Elkies28.K28Z040.datum447.root Elkies28.K28Z040.datum448.root Elkies28.K28Z040.datum449.root
    87864 87865 87866
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum447 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum447 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum447 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum447 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum447 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87864, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum448 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum448 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum448 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum448 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum448 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87865, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum449 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum449 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum449 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum449 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum449 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87866, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148317) =
      [(87864, 2), (87865, 2), (87866, 2)])

/-- Fully split scalar CSR row 148318, above 1131181. -/
theorem row_148318 : ordinaryPi (FullData.A.row (148318 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1131181) := ⟨Elkies28.K28Z040.datum456.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148318 : Fin 149155) 1131181
    Elkies28.K28Z040.datum456.translatedRoot Elkies28.K28Z040.datum457.translatedRoot Elkies28.K28Z040.datum458.translatedRoot
    Elkies28.K28Z040.datum456.exponent Elkies28.K28Z040.datum457.exponent Elkies28.K28Z040.datum458.exponent
    Elkies28.K28Z040.datum456.root Elkies28.K28Z040.datum457.root Elkies28.K28Z040.datum458.root
    87873 87874 87875
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum456 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum456 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum456 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum456 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum456 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87873, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum457 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum457 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum457 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum457 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum457 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87874, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum458 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum458 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum458 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum458 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum458 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87875, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148318) =
      [(87873, 2), (87874, 2), (87875, 2)])

/-- Fully split scalar CSR row 148319, above 1131253. -/
theorem row_148319 : ordinaryPi (FullData.A.row (148319 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1131253) := ⟨Elkies28.K28Z040.datum460.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148319 : Fin 149155) 1131253
    Elkies28.K28Z040.datum460.translatedRoot Elkies28.K28Z040.datum461.translatedRoot Elkies28.K28Z040.datum462.translatedRoot
    Elkies28.K28Z040.datum460.exponent Elkies28.K28Z040.datum461.exponent Elkies28.K28Z040.datum462.exponent
    Elkies28.K28Z040.datum460.root Elkies28.K28Z040.datum461.root Elkies28.K28Z040.datum462.root
    87877 87878 87879
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum460 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum460 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum460 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum460 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum460 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87877, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum461 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum461 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum461 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum461 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum461 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87878, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum462 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum462 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum462 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum462 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum462 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87879, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148319) =
      [(87877, 2), (87878, 2), (87879, 2)])

/-- Fully split scalar CSR row 148320, above 1131259. -/
theorem row_148320 : ordinaryPi (FullData.A.row (148320 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1131259) := ⟨Elkies28.K28Z040.datum463.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148320 : Fin 149155) 1131259
    Elkies28.K28Z040.datum463.translatedRoot Elkies28.K28Z040.datum464.translatedRoot Elkies28.K28Z040.datum465.translatedRoot
    Elkies28.K28Z040.datum463.exponent Elkies28.K28Z040.datum464.exponent Elkies28.K28Z040.datum465.exponent
    Elkies28.K28Z040.datum463.root Elkies28.K28Z040.datum464.root Elkies28.K28Z040.datum465.root
    87880 87881 87882
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum463 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum463 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum463 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum463 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum463 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87880, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum464 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum464 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum464 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum464 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum464 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87881, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum465 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum465 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum465 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum465 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum465 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87882, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148320) =
      [(87880, 2), (87881, 2), (87882, 2)])

/-- Fully split scalar CSR row 148321, above 1131307. -/
theorem row_148321 : ordinaryPi (FullData.A.row (148321 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1131307) := ⟨Elkies28.K28Z040.datum467.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148321 : Fin 149155) 1131307
    Elkies28.K28Z040.datum467.translatedRoot Elkies28.K28Z040.datum468.translatedRoot Elkies28.K28Z040.datum469.translatedRoot
    Elkies28.K28Z040.datum467.exponent Elkies28.K28Z040.datum468.exponent Elkies28.K28Z040.datum469.exponent
    Elkies28.K28Z040.datum467.root Elkies28.K28Z040.datum468.root Elkies28.K28Z040.datum469.root
    87884 87885 87886
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum467 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum467 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum467 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum467 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum467 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87884, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum468 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum468 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum468 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum468 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum468 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87885, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum469 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum469 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum469 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum469 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum469 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87886, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148321) =
      [(87884, 2), (87885, 2), (87886, 2)])

/-- Fully split scalar CSR row 148322, above 1131329. -/
theorem row_148322 : ordinaryPi (FullData.A.row (148322 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1131329) := ⟨Elkies28.K28Z040.datum470.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148322 : Fin 149155) 1131329
    Elkies28.K28Z040.datum470.translatedRoot Elkies28.K28Z040.datum471.translatedRoot Elkies28.K28Z040.datum472.translatedRoot
    Elkies28.K28Z040.datum470.exponent Elkies28.K28Z040.datum471.exponent Elkies28.K28Z040.datum472.exponent
    Elkies28.K28Z040.datum470.root Elkies28.K28Z040.datum471.root Elkies28.K28Z040.datum472.root
    87887 87888 87889
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum470 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum470 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum470 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum470 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum470 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87887, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum471 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum471 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum471 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum471 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum471 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87888, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum472 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum472 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum472 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum472 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum472 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87889, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148322) =
      [(87887, 2), (87888, 2), (87889, 2)])

/-- Fully split scalar CSR row 148323, above 1131437. -/
theorem row_148323 : ordinaryPi (FullData.A.row (148323 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1131437) := ⟨Elkies28.K28Z040.datum479.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148323 : Fin 149155) 1131437
    Elkies28.K28Z040.datum479.translatedRoot Elkies28.K28Z040.datum480.translatedRoot Elkies28.K28Z040.datum481.translatedRoot
    Elkies28.K28Z040.datum479.exponent Elkies28.K28Z040.datum480.exponent Elkies28.K28Z040.datum481.exponent
    Elkies28.K28Z040.datum479.root Elkies28.K28Z040.datum480.root Elkies28.K28Z040.datum481.root
    87896 87897 87898
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum479 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum479 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum479 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum479 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum479 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87896, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum480 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum480 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum480 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum480 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum480 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87897, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum481 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum481 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum481 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum481 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum481 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87898, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148323) =
      [(87896, 2), (87897, 2), (87898, 2)])

/-- Fully split scalar CSR row 148324, above 1131881. -/
theorem row_148324 : ordinaryPi (FullData.A.row (148324 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1131881) := ⟨Elkies28.K28Z040.datum501.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148324 : Fin 149155) 1131881
    Elkies28.K28Z040.datum501.translatedRoot Elkies28.K28Z040.datum502.translatedRoot Elkies28.K28Z040.datum503.translatedRoot
    Elkies28.K28Z040.datum501.exponent Elkies28.K28Z040.datum502.exponent Elkies28.K28Z040.datum503.exponent
    Elkies28.K28Z040.datum501.root Elkies28.K28Z040.datum502.root Elkies28.K28Z040.datum503.root
    87918 87919 87920
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum501 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum501 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum501 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum501 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum501 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87918, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum502 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum502 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum502 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum502 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum502 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87919, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum503 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum503 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum503 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum503 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum503 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87920, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148324) =
      [(87918, 2), (87919, 2), (87920, 2)])

/-- Fully split scalar CSR row 148325, above 1131913. -/
theorem row_148325 : ordinaryPi (FullData.A.row (148325 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1131913) := ⟨Elkies28.K28Z040.datum505.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148325 : Fin 149155) 1131913
    Elkies28.K28Z040.datum505.translatedRoot Elkies28.K28Z040.datum506.translatedRoot Elkies28.K28Z040.datum507.translatedRoot
    Elkies28.K28Z040.datum505.exponent Elkies28.K28Z040.datum506.exponent Elkies28.K28Z040.datum507.exponent
    Elkies28.K28Z040.datum505.root Elkies28.K28Z040.datum506.root Elkies28.K28Z040.datum507.root
    87922 87923 87924
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum505 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum505 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum505 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum505 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum505 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87922, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum506 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum506 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum506 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum506 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum506 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87923, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum507 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum507 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum507 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum507 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum507 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87924, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148325) =
      [(87922, 2), (87923, 2), (87924, 2)])

/-- Fully split scalar CSR row 148326, above 1131917. -/
theorem row_148326 : ordinaryPi (FullData.A.row (148326 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1131917) := ⟨Elkies28.K28Z040.datum508.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148326 : Fin 149155) 1131917
    Elkies28.K28Z040.datum508.translatedRoot Elkies28.K28Z040.datum509.translatedRoot Elkies28.K28Z040.datum510.translatedRoot
    Elkies28.K28Z040.datum508.exponent Elkies28.K28Z040.datum509.exponent Elkies28.K28Z040.datum510.exponent
    Elkies28.K28Z040.datum508.root Elkies28.K28Z040.datum509.root Elkies28.K28Z040.datum510.root
    87925 87926 87927
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum508 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum508 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum508 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum508 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum508 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87925, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum509 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum509 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum509 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum509 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum509 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87926, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum510 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum510 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum510 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum510 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum510 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87927, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148326) =
      [(87925, 2), (87926, 2), (87927, 2)])

/-- Fully split scalar CSR row 148327, above 1131959. -/
theorem row_148327 : ordinaryPi (FullData.A.row (148327 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1131959) := ⟨Elkies28.K28Z040.datum512.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148327 : Fin 149155) 1131959
    Elkies28.K28Z040.datum512.translatedRoot Elkies28.K28Z040.datum513.translatedRoot Elkies28.K28Z040.datum514.translatedRoot
    Elkies28.K28Z040.datum512.exponent Elkies28.K28Z040.datum513.exponent Elkies28.K28Z040.datum514.exponent
    Elkies28.K28Z040.datum512.root Elkies28.K28Z040.datum513.root Elkies28.K28Z040.datum514.root
    87929 87930 87931
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum512 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum512 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum512 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum512 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum512 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87929, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum513 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum513 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum513 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum513 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum513 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87930, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum514 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum514 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum514 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum514 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum514 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87931, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148327) =
      [(87929, 2), (87930, 2), (87931, 2)])

/-- Fully split scalar CSR row 148328, above 1132091. -/
theorem row_148328 : ordinaryPi (FullData.A.row (148328 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1132091) := ⟨Elkies28.K28Z040.datum520.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148328 : Fin 149155) 1132091
    Elkies28.K28Z040.datum520.translatedRoot Elkies28.K28Z040.datum521.translatedRoot Elkies28.K28Z040.datum522.translatedRoot
    Elkies28.K28Z040.datum520.exponent Elkies28.K28Z040.datum521.exponent Elkies28.K28Z040.datum522.exponent
    Elkies28.K28Z040.datum520.root Elkies28.K28Z040.datum521.root Elkies28.K28Z040.datum522.root
    87937 87938 87939
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum520 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum520 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum520 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum520 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum520 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87937, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum521 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum521 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum521 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum521 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum521 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87938, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum522 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum522 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum522 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum522 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum522 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87939, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148328) =
      [(87937, 2), (87938, 2), (87939, 2)])

/-- Fully split scalar CSR row 148329, above 1132123. -/
theorem row_148329 : ordinaryPi (FullData.A.row (148329 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1132123) := ⟨Elkies28.K28Z040.datum523.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148329 : Fin 149155) 1132123
    Elkies28.K28Z040.datum523.translatedRoot Elkies28.K28Z040.datum524.translatedRoot Elkies28.K28Z040.datum525.translatedRoot
    Elkies28.K28Z040.datum523.exponent Elkies28.K28Z040.datum524.exponent Elkies28.K28Z040.datum525.exponent
    Elkies28.K28Z040.datum523.root Elkies28.K28Z040.datum524.root Elkies28.K28Z040.datum525.root
    87940 87941 87942
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum523 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum523 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum523 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum523 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum523 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87940, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum524 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum524 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum524 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum524 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum524 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87941, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum525 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum525 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum525 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum525 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum525 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87942, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148329) =
      [(87940, 2), (87941, 2), (87942, 2)])

/-- Fully split scalar CSR row 148330, above 1132259. -/
theorem row_148330 : ordinaryPi (FullData.A.row (148330 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1132259) := ⟨Elkies28.K28Z040.datum528.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148330 : Fin 149155) 1132259
    Elkies28.K28Z040.datum528.translatedRoot Elkies28.K28Z040.datum529.translatedRoot Elkies28.K28Z040.datum530.translatedRoot
    Elkies28.K28Z040.datum528.exponent Elkies28.K28Z040.datum529.exponent Elkies28.K28Z040.datum530.exponent
    Elkies28.K28Z040.datum528.root Elkies28.K28Z040.datum529.root Elkies28.K28Z040.datum530.root
    87945 87946 87947
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum528 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum528 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum528 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum528 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum528 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87945, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum529 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum529 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum529 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum529 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum529 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87946, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum530 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum530 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum530 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum530 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum530 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87947, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148330) =
      [(87945, 2), (87946, 2), (87947, 2)])

/-- Fully split scalar CSR row 148331, above 1132409. -/
theorem row_148331 : ordinaryPi (FullData.A.row (148331 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1132409) := ⟨Elkies28.K28Z040.datum536.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148331 : Fin 149155) 1132409
    Elkies28.K28Z040.datum536.translatedRoot Elkies28.K28Z040.datum537.translatedRoot Elkies28.K28Z040.datum538.translatedRoot
    Elkies28.K28Z040.datum536.exponent Elkies28.K28Z040.datum537.exponent Elkies28.K28Z040.datum538.exponent
    Elkies28.K28Z040.datum536.root Elkies28.K28Z040.datum537.root Elkies28.K28Z040.datum538.root
    87953 87954 87955
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum536 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum536 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum536 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum536 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum536 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87953, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum537 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum537 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum537 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum537 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum537 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87954, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum538 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum538 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum538 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum538 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum538 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87955, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148331) =
      [(87953, 2), (87954, 2), (87955, 2)])

/-- Fully split scalar CSR row 148332, above 1132477. -/
theorem row_148332 : ordinaryPi (FullData.A.row (148332 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1132477) := ⟨Elkies28.K28Z040.datum542.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148332 : Fin 149155) 1132477
    Elkies28.K28Z040.datum542.translatedRoot Elkies28.K28Z040.datum543.translatedRoot Elkies28.K28Z040.datum544.translatedRoot
    Elkies28.K28Z040.datum542.exponent Elkies28.K28Z040.datum543.exponent Elkies28.K28Z040.datum544.exponent
    Elkies28.K28Z040.datum542.root Elkies28.K28Z040.datum543.root Elkies28.K28Z040.datum544.root
    87959 87960 87961
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum542 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum542 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum542 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum542 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum542 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87959, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum543 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum543 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum543 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum543 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum543 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87960, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum544 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum544 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum544 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum544 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum544 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87961, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148332) =
      [(87959, 2), (87960, 2), (87961, 2)])

/-- Fully split scalar CSR row 148333, above 1132519. -/
theorem row_148333 : ordinaryPi (FullData.A.row (148333 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1132519) := ⟨Elkies28.K28Z040.datum547.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148333 : Fin 149155) 1132519
    Elkies28.K28Z040.datum547.translatedRoot Elkies28.K28Z040.datum548.translatedRoot Elkies28.K28Z040.datum549.translatedRoot
    Elkies28.K28Z040.datum547.exponent Elkies28.K28Z040.datum548.exponent Elkies28.K28Z040.datum549.exponent
    Elkies28.K28Z040.datum547.root Elkies28.K28Z040.datum548.root Elkies28.K28Z040.datum549.root
    87964 87965 87966
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum547 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum547 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum547 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum547 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum547 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87964, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum548 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum548 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum548 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum548 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum548 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87965, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum549 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum549 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum549 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum549 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum549 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87966, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148333) =
      [(87964, 2), (87965, 2), (87966, 2)])

/-- Fully split scalar CSR row 148334, above 1132541. -/
theorem row_148334 : ordinaryPi (FullData.A.row (148334 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1132541) := ⟨Elkies28.K28Z040.datum550.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148334 : Fin 149155) 1132541
    Elkies28.K28Z040.datum550.translatedRoot Elkies28.K28Z040.datum551.translatedRoot Elkies28.K28Z040.datum552.translatedRoot
    Elkies28.K28Z040.datum550.exponent Elkies28.K28Z040.datum551.exponent Elkies28.K28Z040.datum552.exponent
    Elkies28.K28Z040.datum550.root Elkies28.K28Z040.datum551.root Elkies28.K28Z040.datum552.root
    87967 87968 87969
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum550 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum550 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum550 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum550 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum550 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87967, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum551 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum551 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum551 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum551 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum551 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87968, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum552 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum552 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum552 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum552 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum552 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87969, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148334) =
      [(87967, 2), (87968, 2), (87969, 2)])

/-- Fully split scalar CSR row 148335, above 1132627. -/
theorem row_148335 : ordinaryPi (FullData.A.row (148335 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1132627) := ⟨Elkies28.K28Z040.datum557.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148335 : Fin 149155) 1132627
    Elkies28.K28Z040.datum557.translatedRoot Elkies28.K28Z040.datum558.translatedRoot Elkies28.K28Z040.datum559.translatedRoot
    Elkies28.K28Z040.datum557.exponent Elkies28.K28Z040.datum558.exponent Elkies28.K28Z040.datum559.exponent
    Elkies28.K28Z040.datum557.root Elkies28.K28Z040.datum558.root Elkies28.K28Z040.datum559.root
    87974 87975 87976
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum557 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum557 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum557 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum557 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum557 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87974, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum558 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum558 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum558 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum558 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum558 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87975, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum559 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum559 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum559 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum559 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum559 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87976, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148335) =
      [(87974, 2), (87975, 2), (87976, 2)])

/-- Fully split scalar CSR row 148336, above 1132673. -/
theorem row_148336 : ordinaryPi (FullData.A.row (148336 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1132673) := ⟨Elkies28.K28Z040.datum562.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148336 : Fin 149155) 1132673
    Elkies28.K28Z040.datum562.translatedRoot Elkies28.K28Z040.datum563.translatedRoot Elkies28.K28Z040.datum564.translatedRoot
    Elkies28.K28Z040.datum562.exponent Elkies28.K28Z040.datum563.exponent Elkies28.K28Z040.datum564.exponent
    Elkies28.K28Z040.datum562.root Elkies28.K28Z040.datum563.root Elkies28.K28Z040.datum564.root
    87979 87980 87981
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum562 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum562 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum562 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum562 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum562 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87979, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum563 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum563 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum563 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum563 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum563 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87980, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum564 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum564 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum564 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum564 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum564 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87981, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148336) =
      [(87979, 2), (87980, 2), (87981, 2)])

/-- Fully split scalar CSR row 148337, above 1132679. -/
theorem row_148337 : ordinaryPi (FullData.A.row (148337 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1132679) := ⟨Elkies28.K28Z040.datum565.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148337 : Fin 149155) 1132679
    Elkies28.K28Z040.datum565.translatedRoot Elkies28.K28Z040.datum566.translatedRoot Elkies28.K28Z040.datum567.translatedRoot
    Elkies28.K28Z040.datum565.exponent Elkies28.K28Z040.datum566.exponent Elkies28.K28Z040.datum567.exponent
    Elkies28.K28Z040.datum565.root Elkies28.K28Z040.datum566.root Elkies28.K28Z040.datum567.root
    87982 87983 87984
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum565 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum565 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum565 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum565 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum565 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87982, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum566 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum566 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum566 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum566 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum566 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87983, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum567 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum567 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum567 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum567 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum567 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87984, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148337) =
      [(87982, 2), (87983, 2), (87984, 2)])

/-- Fully split scalar CSR row 148338, above 1132753. -/
theorem row_148338 : ordinaryPi (FullData.A.row (148338 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1132753) := ⟨Elkies28.K28Z040.datum570.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148338 : Fin 149155) 1132753
    Elkies28.K28Z040.datum570.translatedRoot Elkies28.K28Z040.datum571.translatedRoot Elkies28.K28Z040.datum572.translatedRoot
    Elkies28.K28Z040.datum570.exponent Elkies28.K28Z040.datum571.exponent Elkies28.K28Z040.datum572.exponent
    Elkies28.K28Z040.datum570.root Elkies28.K28Z040.datum571.root Elkies28.K28Z040.datum572.root
    87987 87988 87989
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum570 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum570 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum570 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum570 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum570 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87987, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum571 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum571 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum571 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum571 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum571 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum572 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum572 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum572 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum572 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum572 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87989, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148338) =
      [(87987, 2), (87988, 2), (87989, 2)])

/-- Fully split scalar CSR row 148339, above 1132787. -/
theorem row_148339 : ordinaryPi (FullData.A.row (148339 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1132787) := ⟨Elkies28.K28Z040.datum573.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148339 : Fin 149155) 1132787
    Elkies28.K28Z040.datum573.translatedRoot Elkies28.K28Z040.datum574.translatedRoot Elkies28.K28Z040.datum575.translatedRoot
    Elkies28.K28Z040.datum573.exponent Elkies28.K28Z040.datum574.exponent Elkies28.K28Z040.datum575.exponent
    Elkies28.K28Z040.datum573.root Elkies28.K28Z040.datum574.root Elkies28.K28Z040.datum575.root
    87990 87991 87992
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum573 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum573 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum573 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum573 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum573 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87990, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum574 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum574 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum574 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum574 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum574 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87991, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum575 ∈ Elkies28.K28C439.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum575 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum575 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum575 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum575 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87992, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148339) =
      [(87990, 2), (87991, 2), (87992, 2)])

/-- Fully split scalar CSR row 148340, above 1132991. -/
theorem row_148340 : ordinaryPi (FullData.A.row (148340 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1132991) := ⟨Elkies28.K28Z040.datum583.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148340 : Fin 149155) 1132991
    Elkies28.K28Z040.datum583.translatedRoot Elkies28.K28Z040.datum584.translatedRoot Elkies28.K28Z040.datum585.translatedRoot
    Elkies28.K28Z040.datum583.exponent Elkies28.K28Z040.datum584.exponent Elkies28.K28Z040.datum585.exponent
    Elkies28.K28Z040.datum583.root Elkies28.K28Z040.datum584.root Elkies28.K28Z040.datum585.root
    88000 88001 88002
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum583 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum583 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum583 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum583 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum583 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88000, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum584 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum584 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum584 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum584 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum584 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88001, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum585 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum585 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum585 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum585 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum585 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88002, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148340) =
      [(88000, 2), (88001, 2), (88002, 2)])

/-- Fully split scalar CSR row 148341, above 1132993. -/
theorem row_148341 : ordinaryPi (FullData.A.row (148341 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1132993) := ⟨Elkies28.K28Z040.datum586.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148341 : Fin 149155) 1132993
    Elkies28.K28Z040.datum586.translatedRoot Elkies28.K28Z040.datum587.translatedRoot Elkies28.K28Z040.datum588.translatedRoot
    Elkies28.K28Z040.datum586.exponent Elkies28.K28Z040.datum587.exponent Elkies28.K28Z040.datum588.exponent
    Elkies28.K28Z040.datum586.root Elkies28.K28Z040.datum587.root Elkies28.K28Z040.datum588.root
    88003 88004 88005
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum586 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum586 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum586 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum586 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum586 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88003, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum587 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum587 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum587 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum587 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum587 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88004, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum588 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum588 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum588 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum588 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum588 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88005, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148341) =
      [(88003, 2), (88004, 2), (88005, 2)])

/-- Fully split scalar CSR row 148342, above 1133147. -/
theorem row_148342 : ordinaryPi (FullData.A.row (148342 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1133147) := ⟨Elkies28.K28Z040.datum592.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148342 : Fin 149155) 1133147
    Elkies28.K28Z040.datum592.translatedRoot Elkies28.K28Z040.datum593.translatedRoot Elkies28.K28Z040.datum594.translatedRoot
    Elkies28.K28Z040.datum592.exponent Elkies28.K28Z040.datum593.exponent Elkies28.K28Z040.datum594.exponent
    Elkies28.K28Z040.datum592.root Elkies28.K28Z040.datum593.root Elkies28.K28Z040.datum594.root
    88009 88010 88011
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum592 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum592 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum592 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum592 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum592 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88009, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum593 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum593 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum593 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum593 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum593 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88010, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum594 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum594 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum594 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum594 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum594 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88011, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148342) =
      [(88009, 2), (88010, 2), (88011, 2)])

/-- Fully split scalar CSR row 148343, above 1133227. -/
theorem row_148343 : ordinaryPi (FullData.A.row (148343 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1133227) := ⟨Elkies28.K28Z040.datum600.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148343 : Fin 149155) 1133227
    Elkies28.K28Z040.datum600.translatedRoot Elkies28.K28Z040.datum601.translatedRoot Elkies28.K28Z040.datum602.translatedRoot
    Elkies28.K28Z040.datum600.exponent Elkies28.K28Z040.datum601.exponent Elkies28.K28Z040.datum602.exponent
    Elkies28.K28Z040.datum600.root Elkies28.K28Z040.datum601.root Elkies28.K28Z040.datum602.root
    88017 88018 88019
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum600 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum600 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum600 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum600 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum600 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88017, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum601 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum601 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum601 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum601 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum601 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88018, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum602 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum602 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum602 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum602 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum602 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88019, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148343) =
      [(88017, 2), (88018, 2), (88019, 2)])

/-- Fully split scalar CSR row 148344, above 1133239. -/
theorem row_148344 : ordinaryPi (FullData.A.row (148344 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1133239) := ⟨Elkies28.K28Z040.datum603.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148344 : Fin 149155) 1133239
    Elkies28.K28Z040.datum603.translatedRoot Elkies28.K28Z040.datum604.translatedRoot Elkies28.K28Z040.datum605.translatedRoot
    Elkies28.K28Z040.datum603.exponent Elkies28.K28Z040.datum604.exponent Elkies28.K28Z040.datum605.exponent
    Elkies28.K28Z040.datum603.root Elkies28.K28Z040.datum604.root Elkies28.K28Z040.datum605.root
    88020 88021 88022
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum603 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum603 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum603 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum603 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum603 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88020, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum604 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum604 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum604 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum604 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum604 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88021, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum605 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum605 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum605 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum605 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum605 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88022, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148344) =
      [(88020, 2), (88021, 2), (88022, 2)])

/-- Fully split scalar CSR row 148345, above 1133357. -/
theorem row_148345 : ordinaryPi (FullData.A.row (148345 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1133357) := ⟨Elkies28.K28Z040.datum610.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148345 : Fin 149155) 1133357
    Elkies28.K28Z040.datum610.translatedRoot Elkies28.K28Z040.datum611.translatedRoot Elkies28.K28Z040.datum612.translatedRoot
    Elkies28.K28Z040.datum610.exponent Elkies28.K28Z040.datum611.exponent Elkies28.K28Z040.datum612.exponent
    Elkies28.K28Z040.datum610.root Elkies28.K28Z040.datum611.root Elkies28.K28Z040.datum612.root
    88027 88028 88029
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum610 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum610 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum610 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum610 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum610 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88027, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum611 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum611 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum611 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum611 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum611 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88028, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum612 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum612 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum612 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum612 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum612 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88029, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148345) =
      [(88027, 2), (88028, 2), (88029, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
