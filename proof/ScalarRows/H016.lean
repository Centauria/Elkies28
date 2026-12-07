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
/-- Fully split scalar CSR row 135246, above 100927. -/
theorem row_135246 : ordinaryPi (FullData.A.row (135246 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 100927) := ⟨Elkies28.K28R048.datum022.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135246 : Fin 149155) 100927
    Elkies28.K28R048.datum022.translatedRoot Elkies28.K28R048.datum023.translatedRoot Elkies28.K28R048.datum024.translatedRoot
    Elkies28.K28R048.datum022.exponent Elkies28.K28R048.datum023.exponent Elkies28.K28R048.datum024.exponent
    Elkies28.K28R048.datum022.root Elkies28.K28R048.datum023.root Elkies28.K28R048.datum024.root
    9639 9640 9641
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum022 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum022 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum022 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9639, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum023 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum023 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum023 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9640, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum024 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum024 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum024 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9641, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135246) =
      [(9639, 2), (9640, 2), (9641, 2)])

/-- Fully split scalar CSR row 135247, above 100931. -/
theorem row_135247 : ordinaryPi (FullData.A.row (135247 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 100931) := ⟨Elkies28.K28R048.datum025.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135247 : Fin 149155) 100931
    Elkies28.K28R048.datum025.translatedRoot Elkies28.K28R048.datum026.translatedRoot Elkies28.K28R048.datum027.translatedRoot
    Elkies28.K28R048.datum025.exponent Elkies28.K28R048.datum026.exponent Elkies28.K28R048.datum027.exponent
    Elkies28.K28R048.datum025.root Elkies28.K28R048.datum026.root Elkies28.K28R048.datum027.root
    9642 9643 9644
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum025 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum025 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum025 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9642, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum026 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum026 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum026 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9643, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum027 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum027 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum027 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9644, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135247) =
      [(9642, 2), (9643, 2), (9644, 2)])

/-- Fully split scalar CSR row 135248, above 100937. -/
theorem row_135248 : ordinaryPi (FullData.A.row (135248 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 100937) := ⟨Elkies28.K28R048.datum028.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135248 : Fin 149155) 100937
    Elkies28.K28R048.datum028.translatedRoot Elkies28.K28R048.datum029.translatedRoot Elkies28.K28R048.datum030.translatedRoot
    Elkies28.K28R048.datum028.exponent Elkies28.K28R048.datum029.exponent Elkies28.K28R048.datum030.exponent
    Elkies28.K28R048.datum028.root Elkies28.K28R048.datum029.root Elkies28.K28R048.datum030.root
    9645 9646 9647
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum028 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum028 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum028 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9645, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum029 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum029 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum029 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9646, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum030 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum030 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum030 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9647, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135248) =
      [(9645, 2), (9646, 2), (9647, 2)])

/-- Fully split scalar CSR row 135249, above 100987. -/
theorem row_135249 : ordinaryPi (FullData.A.row (135249 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 100987) := ⟨Elkies28.K28R048.datum031.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135249 : Fin 149155) 100987
    Elkies28.K28R048.datum031.translatedRoot Elkies28.K28R048.datum032.translatedRoot Elkies28.K28R048.datum033.translatedRoot
    Elkies28.K28R048.datum031.exponent Elkies28.K28R048.datum032.exponent Elkies28.K28R048.datum033.exponent
    Elkies28.K28R048.datum031.root Elkies28.K28R048.datum032.root Elkies28.K28R048.datum033.root
    9648 9649 9650
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum031 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum031 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum031 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9648, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum032 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum032 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum032 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9649, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum033 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum033 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum033 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9650, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135249) =
      [(9648, 2), (9649, 2), (9650, 2)])

/-- Fully split scalar CSR row 135250, above 101021. -/
theorem row_135250 : ordinaryPi (FullData.A.row (135250 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 101021) := ⟨Elkies28.K28R048.datum035.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135250 : Fin 149155) 101021
    Elkies28.K28R048.datum035.translatedRoot Elkies28.K28R048.datum036.translatedRoot Elkies28.K28R048.datum037.translatedRoot
    Elkies28.K28R048.datum035.exponent Elkies28.K28R048.datum036.exponent Elkies28.K28R048.datum037.exponent
    Elkies28.K28R048.datum035.root Elkies28.K28R048.datum036.root Elkies28.K28R048.datum037.root
    9652 9653 9654
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum035 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum035 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum035 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9652, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum036 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum036 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum036 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9653, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum037 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum037 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum037 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9654, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135250) =
      [(9652, 2), (9653, 2), (9654, 2)])

/-- Fully split scalar CSR row 135251, above 101027. -/
theorem row_135251 : ordinaryPi (FullData.A.row (135251 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 101027) := ⟨Elkies28.K28R048.datum038.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135251 : Fin 149155) 101027
    Elkies28.K28R048.datum038.translatedRoot Elkies28.K28R048.datum039.translatedRoot Elkies28.K28R048.datum040.translatedRoot
    Elkies28.K28R048.datum038.exponent Elkies28.K28R048.datum039.exponent Elkies28.K28R048.datum040.exponent
    Elkies28.K28R048.datum038.root Elkies28.K28R048.datum039.root Elkies28.K28R048.datum040.root
    9655 9656 9657
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum038 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum038 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum038 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9655, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum039 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum039 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum039 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9656, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum040 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum040 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum040 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9657, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135251) =
      [(9655, 2), (9656, 2), (9657, 2)])

/-- Fully split scalar CSR row 135252, above 101051. -/
theorem row_135252 : ordinaryPi (FullData.A.row (135252 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 101051) := ⟨Elkies28.K28R048.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135252 : Fin 149155) 101051
    Elkies28.K28R048.datum041.translatedRoot Elkies28.K28R048.datum042.translatedRoot Elkies28.K28R048.datum043.translatedRoot
    Elkies28.K28R048.datum041.exponent Elkies28.K28R048.datum042.exponent Elkies28.K28R048.datum043.exponent
    Elkies28.K28R048.datum041.root Elkies28.K28R048.datum042.root Elkies28.K28R048.datum043.root
    9658 9659 9660
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum041 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum041 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum041 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9658, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum042 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum042 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum042 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9659, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum043 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum043 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum043 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9660, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135252) =
      [(9658, 2), (9659, 2), (9660, 2)])

/-- Fully split scalar CSR row 135253, above 101117. -/
theorem row_135253 : ordinaryPi (FullData.A.row (135253 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 101117) := ⟨Elkies28.K28R048.datum048.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135253 : Fin 149155) 101117
    Elkies28.K28R048.datum048.translatedRoot Elkies28.K28R048.datum049.translatedRoot Elkies28.K28R048.datum050.translatedRoot
    Elkies28.K28R048.datum048.exponent Elkies28.K28R048.datum049.exponent Elkies28.K28R048.datum050.exponent
    Elkies28.K28R048.datum048.root Elkies28.K28R048.datum049.root Elkies28.K28R048.datum050.root
    9665 9666 9667
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum048 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum048 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum048 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9665, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum049 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum049 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum049 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9666, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum050 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum050 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum050 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9667, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135253) =
      [(9665, 2), (9666, 2), (9667, 2)])

/-- Fully split scalar CSR row 135254, above 101159. -/
theorem row_135254 : ordinaryPi (FullData.A.row (135254 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 101159) := ⟨Elkies28.K28R048.datum052.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135254 : Fin 149155) 101159
    Elkies28.K28R048.datum052.translatedRoot Elkies28.K28R048.datum053.translatedRoot Elkies28.K28R048.datum054.translatedRoot
    Elkies28.K28R048.datum052.exponent Elkies28.K28R048.datum053.exponent Elkies28.K28R048.datum054.exponent
    Elkies28.K28R048.datum052.root Elkies28.K28R048.datum053.root Elkies28.K28R048.datum054.root
    9669 9670 9671
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum052 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum052 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum052 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9669, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum053 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum053 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum053 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9670, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum054 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum054 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum054 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9671, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135254) =
      [(9669, 2), (9670, 2), (9671, 2)])

/-- Fully split scalar CSR row 135255, above 101183. -/
theorem row_135255 : ordinaryPi (FullData.A.row (135255 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 101183) := ⟨Elkies28.K28R048.datum055.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135255 : Fin 149155) 101183
    Elkies28.K28R048.datum055.translatedRoot Elkies28.K28R048.datum056.translatedRoot Elkies28.K28R048.datum057.translatedRoot
    Elkies28.K28R048.datum055.exponent Elkies28.K28R048.datum056.exponent Elkies28.K28R048.datum057.exponent
    Elkies28.K28R048.datum055.root Elkies28.K28R048.datum056.root Elkies28.K28R048.datum057.root
    9672 9673 9674
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum055 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum055 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum055 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9672, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum056 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum056 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum056 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9673, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum057 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum057 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum057 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9674, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135255) =
      [(9672, 2), (9673, 2), (9674, 2)])

/-- Fully split scalar CSR row 135256, above 101267. -/
theorem row_135256 : ordinaryPi (FullData.A.row (135256 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 101267) := ⟨Elkies28.K28R048.datum062.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135256 : Fin 149155) 101267
    Elkies28.K28R048.datum062.translatedRoot Elkies28.K28R048.datum063.translatedRoot Elkies28.K28R048.datum064.translatedRoot
    Elkies28.K28R048.datum062.exponent Elkies28.K28R048.datum063.exponent Elkies28.K28R048.datum064.exponent
    Elkies28.K28R048.datum062.root Elkies28.K28R048.datum063.root Elkies28.K28R048.datum064.root
    9679 9680 9681
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum062 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum062 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum062 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9679, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum063 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum063 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum063 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9680, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum064 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum064 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum064 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9681, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135256) =
      [(9679, 2), (9680, 2), (9681, 2)])

/-- Fully split scalar CSR row 135257, above 101359. -/
theorem row_135257 : ordinaryPi (FullData.A.row (135257 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 101359) := ⟨Elkies28.K28R048.datum071.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135257 : Fin 149155) 101359
    Elkies28.K28R048.datum071.translatedRoot Elkies28.K28R048.datum072.translatedRoot Elkies28.K28R048.datum073.translatedRoot
    Elkies28.K28R048.datum071.exponent Elkies28.K28R048.datum072.exponent Elkies28.K28R048.datum073.exponent
    Elkies28.K28R048.datum071.root Elkies28.K28R048.datum072.root Elkies28.K28R048.datum073.root
    9688 9689 9690
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum071 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum071 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum071 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9688, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum072 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum072 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum072 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9689, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum073 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum073 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum073 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9690, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135257) =
      [(9688, 2), (9689, 2), (9690, 2)])

/-- Fully split scalar CSR row 135258, above 101501. -/
theorem row_135258 : ordinaryPi (FullData.A.row (135258 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 101501) := ⟨Elkies28.K28R048.datum079.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135258 : Fin 149155) 101501
    Elkies28.K28R048.datum079.translatedRoot Elkies28.K28R048.datum080.translatedRoot Elkies28.K28R048.datum081.translatedRoot
    Elkies28.K28R048.datum079.exponent Elkies28.K28R048.datum080.exponent Elkies28.K28R048.datum081.exponent
    Elkies28.K28R048.datum079.root Elkies28.K28R048.datum080.root Elkies28.K28R048.datum081.root
    9696 9697 9698
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum079 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum079 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum079 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9696, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum080 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum080 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum080 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9697, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum081 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum081 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum081 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9698, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135258) =
      [(9696, 2), (9697, 2), (9698, 2)])

/-- Fully split scalar CSR row 135259, above 101531. -/
theorem row_135259 : ordinaryPi (FullData.A.row (135259 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 101531) := ⟨Elkies28.K28R048.datum085.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135259 : Fin 149155) 101531
    Elkies28.K28R048.datum085.translatedRoot Elkies28.K28R048.datum086.translatedRoot Elkies28.K28R048.datum087.translatedRoot
    Elkies28.K28R048.datum085.exponent Elkies28.K28R048.datum086.exponent Elkies28.K28R048.datum087.exponent
    Elkies28.K28R048.datum085.root Elkies28.K28R048.datum086.root Elkies28.K28R048.datum087.root
    9702 9703 9704
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum085 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum085 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum085 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9702, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum086 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum086 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum086 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9703, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum087 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum087 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum087 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9704, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135259) =
      [(9702, 2), (9703, 2), (9704, 2)])

/-- Fully split scalar CSR row 135260, above 101537. -/
theorem row_135260 : ordinaryPi (FullData.A.row (135260 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 101537) := ⟨Elkies28.K28R048.datum089.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135260 : Fin 149155) 101537
    Elkies28.K28R048.datum089.translatedRoot Elkies28.K28R048.datum090.translatedRoot Elkies28.K28R048.datum091.translatedRoot
    Elkies28.K28R048.datum089.exponent Elkies28.K28R048.datum090.exponent Elkies28.K28R048.datum091.exponent
    Elkies28.K28R048.datum089.root Elkies28.K28R048.datum090.root Elkies28.K28R048.datum091.root
    9706 9707 9708
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum089 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum089 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum089 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9706, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum090 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum090 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum090 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9707, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum091 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum091 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum091 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9708, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135260) =
      [(9706, 2), (9707, 2), (9708, 2)])

/-- Fully split scalar CSR row 135261, above 101599. -/
theorem row_135261 : ordinaryPi (FullData.A.row (135261 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 101599) := ⟨Elkies28.K28R048.datum094.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135261 : Fin 149155) 101599
    Elkies28.K28R048.datum094.translatedRoot Elkies28.K28R048.datum095.translatedRoot Elkies28.K28R048.datum096.translatedRoot
    Elkies28.K28R048.datum094.exponent Elkies28.K28R048.datum095.exponent Elkies28.K28R048.datum096.exponent
    Elkies28.K28R048.datum094.root Elkies28.K28R048.datum095.root Elkies28.K28R048.datum096.root
    9711 9712 9713
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum094 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum094 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum094 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9711, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum095 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum095 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum095 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9712, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum096 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum096 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum096 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9713, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135261) =
      [(9711, 2), (9712, 2), (9713, 2)])

/-- Fully split scalar CSR row 135262, above 101681. -/
theorem row_135262 : ordinaryPi (FullData.A.row (135262 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 101681) := ⟨Elkies28.K28R048.datum100.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135262 : Fin 149155) 101681
    Elkies28.K28R048.datum100.translatedRoot Elkies28.K28R048.datum101.translatedRoot Elkies28.K28R048.datum102.translatedRoot
    Elkies28.K28R048.datum100.exponent Elkies28.K28R048.datum101.exponent Elkies28.K28R048.datum102.exponent
    Elkies28.K28R048.datum100.root Elkies28.K28R048.datum101.root Elkies28.K28R048.datum102.root
    9717 9718 9719
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum100 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum100 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum100 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9717, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum101 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum101 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum101 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9718, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum102 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum102 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum102 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9719, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135262) =
      [(9717, 2), (9718, 2), (9719, 2)])

/-- Fully split scalar CSR row 135263, above 101719. -/
theorem row_135263 : ordinaryPi (FullData.A.row (135263 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 101719) := ⟨Elkies28.K28R048.datum105.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135263 : Fin 149155) 101719
    Elkies28.K28R048.datum105.translatedRoot Elkies28.K28R048.datum106.translatedRoot Elkies28.K28R048.datum107.translatedRoot
    Elkies28.K28R048.datum105.exponent Elkies28.K28R048.datum106.exponent Elkies28.K28R048.datum107.exponent
    Elkies28.K28R048.datum105.root Elkies28.K28R048.datum106.root Elkies28.K28R048.datum107.root
    9722 9723 9724
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum105 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum105 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum105 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9722, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum106 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum106 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum106 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9723, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum107 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum107 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum107 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9724, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135263) =
      [(9722, 2), (9723, 2), (9724, 2)])

/-- Fully split scalar CSR row 135264, above 101723. -/
theorem row_135264 : ordinaryPi (FullData.A.row (135264 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 101723) := ⟨Elkies28.K28R048.datum108.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135264 : Fin 149155) 101723
    Elkies28.K28R048.datum108.translatedRoot Elkies28.K28R048.datum109.translatedRoot Elkies28.K28R048.datum110.translatedRoot
    Elkies28.K28R048.datum108.exponent Elkies28.K28R048.datum109.exponent Elkies28.K28R048.datum110.exponent
    Elkies28.K28R048.datum108.root Elkies28.K28R048.datum109.root Elkies28.K28R048.datum110.root
    9725 9726 9727
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum108 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum108 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum108 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum109 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum109 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum109 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9726, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum110 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum110 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum110 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9727, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135264) =
      [(9725, 2), (9726, 2), (9727, 2)])

/-- Fully split scalar CSR row 135265, above 101789. -/
theorem row_135265 : ordinaryPi (FullData.A.row (135265 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 101789) := ⟨Elkies28.K28R048.datum113.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135265 : Fin 149155) 101789
    Elkies28.K28R048.datum113.translatedRoot Elkies28.K28R048.datum114.translatedRoot Elkies28.K28R048.datum115.translatedRoot
    Elkies28.K28R048.datum113.exponent Elkies28.K28R048.datum114.exponent Elkies28.K28R048.datum115.exponent
    Elkies28.K28R048.datum113.root Elkies28.K28R048.datum114.root Elkies28.K28R048.datum115.root
    9730 9731 9732
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum113 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum113 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum113 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9730, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum114 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum114 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum114 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9731, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum115 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum115 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum115 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9732, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135265) =
      [(9730, 2), (9731, 2), (9732, 2)])

/-- Fully split scalar CSR row 135266, above 101833. -/
theorem row_135266 : ordinaryPi (FullData.A.row (135266 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 101833) := ⟨Elkies28.K28R048.datum118.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135266 : Fin 149155) 101833
    Elkies28.K28R048.datum118.translatedRoot Elkies28.K28R048.datum119.translatedRoot Elkies28.K28R048.datum120.translatedRoot
    Elkies28.K28R048.datum118.exponent Elkies28.K28R048.datum119.exponent Elkies28.K28R048.datum120.exponent
    Elkies28.K28R048.datum118.root Elkies28.K28R048.datum119.root Elkies28.K28R048.datum120.root
    9735 9736 9737
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum118 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum118 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum118 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9735, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum119 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum119 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum119 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9736, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum120 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum120 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum120 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9737, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135266) =
      [(9735, 2), (9736, 2), (9737, 2)])

/-- Fully split scalar CSR row 135267, above 101863. -/
theorem row_135267 : ordinaryPi (FullData.A.row (135267 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 101863) := ⟨Elkies28.K28R048.datum122.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135267 : Fin 149155) 101863
    Elkies28.K28R048.datum122.translatedRoot Elkies28.K28R048.datum123.translatedRoot Elkies28.K28R048.datum124.translatedRoot
    Elkies28.K28R048.datum122.exponent Elkies28.K28R048.datum123.exponent Elkies28.K28R048.datum124.exponent
    Elkies28.K28R048.datum122.root Elkies28.K28R048.datum123.root Elkies28.K28R048.datum124.root
    9739 9740 9741
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum122 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum122 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum122 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9739, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum123 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum123 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum123 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9740, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum124 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum124 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum124 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9741, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135267) =
      [(9739, 2), (9740, 2), (9741, 2)])

/-- Fully split scalar CSR row 135268, above 102071. -/
theorem row_135268 : ordinaryPi (FullData.A.row (135268 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 102071) := ⟨Elkies28.K28R048.datum138.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135268 : Fin 149155) 102071
    Elkies28.K28R048.datum138.translatedRoot Elkies28.K28R048.datum139.translatedRoot Elkies28.K28R048.datum140.translatedRoot
    Elkies28.K28R048.datum138.exponent Elkies28.K28R048.datum139.exponent Elkies28.K28R048.datum140.exponent
    Elkies28.K28R048.datum138.root Elkies28.K28R048.datum139.root Elkies28.K28R048.datum140.root
    9755 9756 9757
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum138 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum138 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum138 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9755, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum139 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum139 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum139 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9756, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum140 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum140 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum140 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9757, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135268) =
      [(9755, 2), (9756, 2), (9757, 2)])

/-- Fully split scalar CSR row 135269, above 102101. -/
theorem row_135269 : ordinaryPi (FullData.A.row (135269 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 102101) := ⟨Elkies28.K28R048.datum143.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135269 : Fin 149155) 102101
    Elkies28.K28R048.datum143.translatedRoot Elkies28.K28R048.datum144.translatedRoot Elkies28.K28R048.datum145.translatedRoot
    Elkies28.K28R048.datum143.exponent Elkies28.K28R048.datum144.exponent Elkies28.K28R048.datum145.exponent
    Elkies28.K28R048.datum143.root Elkies28.K28R048.datum144.root Elkies28.K28R048.datum145.root
    9760 9761 9762
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum143 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum143 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum143 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9760, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum144 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum144 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum144 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9761, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum145 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum145 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum145 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9762, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135269) =
      [(9760, 2), (9761, 2), (9762, 2)])

/-- Fully split scalar CSR row 135270, above 102107. -/
theorem row_135270 : ordinaryPi (FullData.A.row (135270 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 102107) := ⟨Elkies28.K28R048.datum146.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135270 : Fin 149155) 102107
    Elkies28.K28R048.datum146.translatedRoot Elkies28.K28R048.datum147.translatedRoot Elkies28.K28R048.datum148.translatedRoot
    Elkies28.K28R048.datum146.exponent Elkies28.K28R048.datum147.exponent Elkies28.K28R048.datum148.exponent
    Elkies28.K28R048.datum146.root Elkies28.K28R048.datum147.root Elkies28.K28R048.datum148.root
    9763 9764 9765
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum146 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum146 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum146 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9763, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum147 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum147 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum147 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9764, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum148 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum148 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum148 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9765, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135270) =
      [(9763, 2), (9764, 2), (9765, 2)])

/-- Fully split scalar CSR row 135271, above 102253. -/
theorem row_135271 : ordinaryPi (FullData.A.row (135271 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 102253) := ⟨Elkies28.K28R048.datum156.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135271 : Fin 149155) 102253
    Elkies28.K28R048.datum156.translatedRoot Elkies28.K28R048.datum157.translatedRoot Elkies28.K28R048.datum158.translatedRoot
    Elkies28.K28R048.datum156.exponent Elkies28.K28R048.datum157.exponent Elkies28.K28R048.datum158.exponent
    Elkies28.K28R048.datum156.root Elkies28.K28R048.datum157.root Elkies28.K28R048.datum158.root
    9773 9774 9775
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum156 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum156 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum156 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9773, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum157 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum157 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum157 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9774, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum158 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum158 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum158 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9775, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135271) =
      [(9773, 2), (9774, 2), (9775, 2)])

/-- Fully split scalar CSR row 135272, above 102299. -/
theorem row_135272 : ordinaryPi (FullData.A.row (135272 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 102299) := ⟨Elkies28.K28R048.datum161.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135272 : Fin 149155) 102299
    Elkies28.K28R048.datum161.translatedRoot Elkies28.K28R048.datum162.translatedRoot Elkies28.K28R048.datum163.translatedRoot
    Elkies28.K28R048.datum161.exponent Elkies28.K28R048.datum162.exponent Elkies28.K28R048.datum163.exponent
    Elkies28.K28R048.datum161.root Elkies28.K28R048.datum162.root Elkies28.K28R048.datum163.root
    9778 9779 9780
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum161 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum161 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum161 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9778, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum162 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum162 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum162 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9779, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum163 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum163 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum163 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9780, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135272) =
      [(9778, 2), (9779, 2), (9780, 2)])

/-- Fully split scalar CSR row 135273, above 102407. -/
theorem row_135273 : ordinaryPi (FullData.A.row (135273 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 102407) := ⟨Elkies28.K28R048.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135273 : Fin 149155) 102407
    Elkies28.K28R048.datum168.translatedRoot Elkies28.K28R048.datum169.translatedRoot Elkies28.K28R048.datum170.translatedRoot
    Elkies28.K28R048.datum168.exponent Elkies28.K28R048.datum169.exponent Elkies28.K28R048.datum170.exponent
    Elkies28.K28R048.datum168.root Elkies28.K28R048.datum169.root Elkies28.K28R048.datum170.root
    9785 9786 9787
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum168 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum168 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum168 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9785, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum169 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum169 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum169 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9786, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum170 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum170 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum170 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9787, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135273) =
      [(9785, 2), (9786, 2), (9787, 2)])

/-- Fully split scalar CSR row 135274, above 102481. -/
theorem row_135274 : ordinaryPi (FullData.A.row (135274 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 102481) := ⟨Elkies28.K28R048.datum174.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135274 : Fin 149155) 102481
    Elkies28.K28R048.datum174.translatedRoot Elkies28.K28R048.datum175.translatedRoot Elkies28.K28R048.datum176.translatedRoot
    Elkies28.K28R048.datum174.exponent Elkies28.K28R048.datum175.exponent Elkies28.K28R048.datum176.exponent
    Elkies28.K28R048.datum174.root Elkies28.K28R048.datum175.root Elkies28.K28R048.datum176.root
    9791 9792 9793
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum174 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum174 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum174 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9791, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum175 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum175 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum175 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9792, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum176 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum176 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum176 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9793, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135274) =
      [(9791, 2), (9792, 2), (9793, 2)])

/-- Fully split scalar CSR row 135275, above 102497. -/
theorem row_135275 : ordinaryPi (FullData.A.row (135275 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 102497) := ⟨Elkies28.K28R048.datum177.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135275 : Fin 149155) 102497
    Elkies28.K28R048.datum177.translatedRoot Elkies28.K28R048.datum178.translatedRoot Elkies28.K28R048.datum179.translatedRoot
    Elkies28.K28R048.datum177.exponent Elkies28.K28R048.datum178.exponent Elkies28.K28R048.datum179.exponent
    Elkies28.K28R048.datum177.root Elkies28.K28R048.datum178.root Elkies28.K28R048.datum179.root
    9794 9795 9796
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum177 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum177 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum177 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9794, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum178 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum178 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum178 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9795, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum179 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum179 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum179 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9796, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135275) =
      [(9794, 2), (9795, 2), (9796, 2)])

/-- Fully split scalar CSR row 135276, above 102523. -/
theorem row_135276 : ordinaryPi (FullData.A.row (135276 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 102523) := ⟨Elkies28.K28R048.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135276 : Fin 149155) 102523
    Elkies28.K28R048.datum181.translatedRoot Elkies28.K28R048.datum182.translatedRoot Elkies28.K28R048.datum183.translatedRoot
    Elkies28.K28R048.datum181.exponent Elkies28.K28R048.datum182.exponent Elkies28.K28R048.datum183.exponent
    Elkies28.K28R048.datum181.root Elkies28.K28R048.datum182.root Elkies28.K28R048.datum183.root
    9798 9799 9800
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum181 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum181 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum181 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9798, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum182 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum182 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum182 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9799, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum183 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum183 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum183 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9800, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135276) =
      [(9798, 2), (9799, 2), (9800, 2)])

/-- Fully split scalar CSR row 135277, above 102533. -/
theorem row_135277 : ordinaryPi (FullData.A.row (135277 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 102533) := ⟨Elkies28.K28R048.datum184.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135277 : Fin 149155) 102533
    Elkies28.K28R048.datum184.translatedRoot Elkies28.K28R048.datum185.translatedRoot Elkies28.K28R048.datum186.translatedRoot
    Elkies28.K28R048.datum184.exponent Elkies28.K28R048.datum185.exponent Elkies28.K28R048.datum186.exponent
    Elkies28.K28R048.datum184.root Elkies28.K28R048.datum185.root Elkies28.K28R048.datum186.root
    9801 9802 9803
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum184 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum184 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum184 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9801, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum185 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum185 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum185 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9802, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum186 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum186 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum186 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9803, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135277) =
      [(9801, 2), (9802, 2), (9803, 2)])

/-- Fully split scalar CSR row 135278, above 102607. -/
theorem row_135278 : ordinaryPi (FullData.A.row (135278 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 102607) := ⟨Elkies28.K28R048.datum193.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135278 : Fin 149155) 102607
    Elkies28.K28R048.datum193.translatedRoot Elkies28.K28R048.datum194.translatedRoot Elkies28.K28R048.datum195.translatedRoot
    Elkies28.K28R048.datum193.exponent Elkies28.K28R048.datum194.exponent Elkies28.K28R048.datum195.exponent
    Elkies28.K28R048.datum193.root Elkies28.K28R048.datum194.root Elkies28.K28R048.datum195.root
    9810 9811 9812
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum193 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum193 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum193 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9810, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum194 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum194 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum194 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9811, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum195 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum195 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum195 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9812, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135278) =
      [(9810, 2), (9811, 2), (9812, 2)])

/-- Fully split scalar CSR row 135279, above 102673. -/
theorem row_135279 : ordinaryPi (FullData.A.row (135279 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 102673) := ⟨Elkies28.K28R048.datum199.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135279 : Fin 149155) 102673
    Elkies28.K28R048.datum199.translatedRoot Elkies28.K28R049.datum000.translatedRoot Elkies28.K28R049.datum001.translatedRoot
    Elkies28.K28R048.datum199.exponent Elkies28.K28R049.datum000.exponent Elkies28.K28R049.datum001.exponent
    Elkies28.K28R048.datum199.root Elkies28.K28R049.datum000.root Elkies28.K28R049.datum001.root
    9816 9817 9818
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum199 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum199 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum199 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9816, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum000 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum000 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum000 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9817, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum001 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum001 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum001 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9818, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135279) =
      [(9816, 2), (9817, 2), (9818, 2)])

/-- Fully split scalar CSR row 135280, above 102797. -/
theorem row_135280 : ordinaryPi (FullData.A.row (135280 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 102797) := ⟨Elkies28.K28R049.datum008.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135280 : Fin 149155) 102797
    Elkies28.K28R049.datum008.translatedRoot Elkies28.K28R049.datum009.translatedRoot Elkies28.K28R049.datum010.translatedRoot
    Elkies28.K28R049.datum008.exponent Elkies28.K28R049.datum009.exponent Elkies28.K28R049.datum010.exponent
    Elkies28.K28R049.datum008.root Elkies28.K28R049.datum009.root Elkies28.K28R049.datum010.root
    9825 9826 9827
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum008 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum008 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum008 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9825, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum009 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum009 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum009 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9826, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum010 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum010 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum010 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9827, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135280) =
      [(9825, 2), (9826, 2), (9827, 2)])

/-- Fully split scalar CSR row 135281, above 102911. -/
theorem row_135281 : ordinaryPi (FullData.A.row (135281 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 102911) := ⟨Elkies28.K28R049.datum015.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135281 : Fin 149155) 102911
    Elkies28.K28R049.datum015.translatedRoot Elkies28.K28R049.datum016.translatedRoot Elkies28.K28R049.datum017.translatedRoot
    Elkies28.K28R049.datum015.exponent Elkies28.K28R049.datum016.exponent Elkies28.K28R049.datum017.exponent
    Elkies28.K28R049.datum015.root Elkies28.K28R049.datum016.root Elkies28.K28R049.datum017.root
    9832 9833 9834
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum015 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum015 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum015 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9832, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum016 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum016 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum016 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum017 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum017 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum017 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9834, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135281) =
      [(9832, 2), (9833, 2), (9834, 2)])

/-- Fully split scalar CSR row 135282, above 103007. -/
theorem row_135282 : ordinaryPi (FullData.A.row (135282 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 103007) := ⟨Elkies28.K28R049.datum023.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135282 : Fin 149155) 103007
    Elkies28.K28R049.datum023.translatedRoot Elkies28.K28R049.datum024.translatedRoot Elkies28.K28R049.datum025.translatedRoot
    Elkies28.K28R049.datum023.exponent Elkies28.K28R049.datum024.exponent Elkies28.K28R049.datum025.exponent
    Elkies28.K28R049.datum023.root Elkies28.K28R049.datum024.root Elkies28.K28R049.datum025.root
    9840 9841 9842
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum023 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum023 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum023 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9840, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum024 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum024 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum024 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9841, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum025 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum025 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum025 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9842, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135282) =
      [(9840, 2), (9841, 2), (9842, 2)])

/-- Fully split scalar CSR row 135283, above 103099. -/
theorem row_135283 : ordinaryPi (FullData.A.row (135283 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 103099) := ⟨Elkies28.K28R049.datum031.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135283 : Fin 149155) 103099
    Elkies28.K28R049.datum031.translatedRoot Elkies28.K28R049.datum032.translatedRoot Elkies28.K28R049.datum033.translatedRoot
    Elkies28.K28R049.datum031.exponent Elkies28.K28R049.datum032.exponent Elkies28.K28R049.datum033.exponent
    Elkies28.K28R049.datum031.root Elkies28.K28R049.datum032.root Elkies28.K28R049.datum033.root
    9848 9849 9850
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum031 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum031 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum031 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9848, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum032 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum032 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum032 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum033 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum033 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum033 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9850, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135283) =
      [(9848, 2), (9849, 2), (9850, 2)])

/-- Fully split scalar CSR row 135284, above 103289. -/
theorem row_135284 : ordinaryPi (FullData.A.row (135284 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 103289) := ⟨Elkies28.K28R049.datum039.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135284 : Fin 149155) 103289
    Elkies28.K28R049.datum039.translatedRoot Elkies28.K28R049.datum040.translatedRoot Elkies28.K28R049.datum041.translatedRoot
    Elkies28.K28R049.datum039.exponent Elkies28.K28R049.datum040.exponent Elkies28.K28R049.datum041.exponent
    Elkies28.K28R049.datum039.root Elkies28.K28R049.datum040.root Elkies28.K28R049.datum041.root
    9856 9857 9858
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum039 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum039 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum039 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9856, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum040 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum040 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum040 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9857, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum041 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum041 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum041 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9858, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135284) =
      [(9856, 2), (9857, 2), (9858, 2)])

/-- Fully split scalar CSR row 135285, above 103421. -/
theorem row_135285 : ordinaryPi (FullData.A.row (135285 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 103421) := ⟨Elkies28.K28R049.datum047.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135285 : Fin 149155) 103421
    Elkies28.K28R049.datum047.translatedRoot Elkies28.K28R049.datum048.translatedRoot Elkies28.K28R049.datum049.translatedRoot
    Elkies28.K28R049.datum047.exponent Elkies28.K28R049.datum048.exponent Elkies28.K28R049.datum049.exponent
    Elkies28.K28R049.datum047.root Elkies28.K28R049.datum048.root Elkies28.K28R049.datum049.root
    9864 9865 9866
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum047 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum047 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum047 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9864, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum048 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum048 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum048 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9865, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum049 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum049 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum049 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9866, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135285) =
      [(9864, 2), (9865, 2), (9866, 2)])

/-- Fully split scalar CSR row 135286, above 103529. -/
theorem row_135286 : ordinaryPi (FullData.A.row (135286 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 103529) := ⟨Elkies28.K28R049.datum054.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135286 : Fin 149155) 103529
    Elkies28.K28R049.datum054.translatedRoot Elkies28.K28R049.datum055.translatedRoot Elkies28.K28R049.datum056.translatedRoot
    Elkies28.K28R049.datum054.exponent Elkies28.K28R049.datum055.exponent Elkies28.K28R049.datum056.exponent
    Elkies28.K28R049.datum054.root Elkies28.K28R049.datum055.root Elkies28.K28R049.datum056.root
    9871 9872 9873
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum054 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum054 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum054 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9871, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum055 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum055 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum055 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9872, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum056 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum056 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum056 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9873, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135286) =
      [(9871, 2), (9872, 2), (9873, 2)])

/-- Fully split scalar CSR row 135287, above 103577. -/
theorem row_135287 : ordinaryPi (FullData.A.row (135287 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 103577) := ⟨Elkies28.K28R049.datum061.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135287 : Fin 149155) 103577
    Elkies28.K28R049.datum061.translatedRoot Elkies28.K28R049.datum062.translatedRoot Elkies28.K28R049.datum063.translatedRoot
    Elkies28.K28R049.datum061.exponent Elkies28.K28R049.datum062.exponent Elkies28.K28R049.datum063.exponent
    Elkies28.K28R049.datum061.root Elkies28.K28R049.datum062.root Elkies28.K28R049.datum063.root
    9878 9879 9880
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum061 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum061 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum061 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9878, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum062 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum062 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum062 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9879, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum063 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum063 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum063 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9880, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135287) =
      [(9878, 2), (9879, 2), (9880, 2)])

/-- Fully split scalar CSR row 135288, above 103619. -/
theorem row_135288 : ordinaryPi (FullData.A.row (135288 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 103619) := ⟨Elkies28.K28R049.datum065.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135288 : Fin 149155) 103619
    Elkies28.K28R049.datum065.translatedRoot Elkies28.K28R049.datum066.translatedRoot Elkies28.K28R049.datum067.translatedRoot
    Elkies28.K28R049.datum065.exponent Elkies28.K28R049.datum066.exponent Elkies28.K28R049.datum067.exponent
    Elkies28.K28R049.datum065.root Elkies28.K28R049.datum066.root Elkies28.K28R049.datum067.root
    9882 9883 9884
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum065 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum065 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum065 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9882, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum066 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum066 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum066 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9883, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum067 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum067 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum067 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9884, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135288) =
      [(9882, 2), (9883, 2), (9884, 2)])

/-- Fully split scalar CSR row 135289, above 103903. -/
theorem row_135289 : ordinaryPi (FullData.A.row (135289 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 103903) := ⟨Elkies28.K28R049.datum080.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135289 : Fin 149155) 103903
    Elkies28.K28R049.datum080.translatedRoot Elkies28.K28R049.datum081.translatedRoot Elkies28.K28R049.datum082.translatedRoot
    Elkies28.K28R049.datum080.exponent Elkies28.K28R049.datum081.exponent Elkies28.K28R049.datum082.exponent
    Elkies28.K28R049.datum080.root Elkies28.K28R049.datum081.root Elkies28.K28R049.datum082.root
    9897 9898 9899
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum080 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum080 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum080 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9897, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum081 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum081 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum081 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9898, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum082 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum082 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum082 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9899, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135289) =
      [(9897, 2), (9898, 2), (9899, 2)])

/-- Fully split scalar CSR row 135290, above 103919. -/
theorem row_135290 : ordinaryPi (FullData.A.row (135290 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 103919) := ⟨Elkies28.K28R049.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135290 : Fin 149155) 103919
    Elkies28.K28R049.datum084.translatedRoot Elkies28.K28R049.datum085.translatedRoot Elkies28.K28R049.datum086.translatedRoot
    Elkies28.K28R049.datum084.exponent Elkies28.K28R049.datum085.exponent Elkies28.K28R049.datum086.exponent
    Elkies28.K28R049.datum084.root Elkies28.K28R049.datum085.root Elkies28.K28R049.datum086.root
    9901 9902 9903
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum084 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum084 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum084 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9901, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum085 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum085 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum085 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9902, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum086 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum086 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum086 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9903, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135290) =
      [(9901, 2), (9902, 2), (9903, 2)])

/-- Fully split scalar CSR row 135291, above 104021. -/
theorem row_135291 : ordinaryPi (FullData.A.row (135291 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 104021) := ⟨Elkies28.K28R049.datum092.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135291 : Fin 149155) 104021
    Elkies28.K28R049.datum092.translatedRoot Elkies28.K28R049.datum093.translatedRoot Elkies28.K28R049.datum094.translatedRoot
    Elkies28.K28R049.datum092.exponent Elkies28.K28R049.datum093.exponent Elkies28.K28R049.datum094.exponent
    Elkies28.K28R049.datum092.root Elkies28.K28R049.datum093.root Elkies28.K28R049.datum094.root
    9909 9910 9911
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum092 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum092 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum092 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9909, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum093 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum093 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum093 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9910, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum094 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum094 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum094 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9911, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135291) =
      [(9909, 2), (9910, 2), (9911, 2)])

/-- Fully split scalar CSR row 135292, above 104119. -/
theorem row_135292 : ordinaryPi (FullData.A.row (135292 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 104119) := ⟨Elkies28.K28R049.datum101.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135292 : Fin 149155) 104119
    Elkies28.K28R049.datum101.translatedRoot Elkies28.K28R049.datum102.translatedRoot Elkies28.K28R049.datum103.translatedRoot
    Elkies28.K28R049.datum101.exponent Elkies28.K28R049.datum102.exponent Elkies28.K28R049.datum103.exponent
    Elkies28.K28R049.datum101.root Elkies28.K28R049.datum102.root Elkies28.K28R049.datum103.root
    9918 9919 9920
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum101 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum101 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum101 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9918, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum102 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum102 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum102 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9919, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum103 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum103 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum103 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9920, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135292) =
      [(9918, 2), (9919, 2), (9920, 2)])

/-- Fully split scalar CSR row 135293, above 104183. -/
theorem row_135293 : ordinaryPi (FullData.A.row (135293 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 104183) := ⟨Elkies28.K28R049.datum108.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135293 : Fin 149155) 104183
    Elkies28.K28R049.datum108.translatedRoot Elkies28.K28R049.datum109.translatedRoot Elkies28.K28R049.datum110.translatedRoot
    Elkies28.K28R049.datum108.exponent Elkies28.K28R049.datum109.exponent Elkies28.K28R049.datum110.exponent
    Elkies28.K28R049.datum108.root Elkies28.K28R049.datum109.root Elkies28.K28R049.datum110.root
    9925 9926 9927
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum108 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum108 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum108 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9925, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum109 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum109 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum109 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9926, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum110 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum110 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum110 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9927, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135293) =
      [(9925, 2), (9926, 2), (9927, 2)])

/-- Fully split scalar CSR row 135294, above 104239. -/
theorem row_135294 : ordinaryPi (FullData.A.row (135294 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 104239) := ⟨Elkies28.K28R049.datum112.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135294 : Fin 149155) 104239
    Elkies28.K28R049.datum112.translatedRoot Elkies28.K28R049.datum113.translatedRoot Elkies28.K28R049.datum114.translatedRoot
    Elkies28.K28R049.datum112.exponent Elkies28.K28R049.datum113.exponent Elkies28.K28R049.datum114.exponent
    Elkies28.K28R049.datum112.root Elkies28.K28R049.datum113.root Elkies28.K28R049.datum114.root
    9929 9930 9931
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum112 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum112 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum112 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9929, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum113 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum113 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum113 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9930, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum114 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum114 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum114 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9931, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135294) =
      [(9929, 2), (9930, 2), (9931, 2)])

/-- Fully split scalar CSR row 135295, above 104309. -/
theorem row_135295 : ordinaryPi (FullData.A.row (135295 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 104309) := ⟨Elkies28.K28R049.datum118.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135295 : Fin 149155) 104309
    Elkies28.K28R049.datum118.translatedRoot Elkies28.K28R049.datum119.translatedRoot Elkies28.K28R049.datum120.translatedRoot
    Elkies28.K28R049.datum118.exponent Elkies28.K28R049.datum119.exponent Elkies28.K28R049.datum120.exponent
    Elkies28.K28R049.datum118.root Elkies28.K28R049.datum119.root Elkies28.K28R049.datum120.root
    9935 9936 9937
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum118 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum118 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum118 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9935, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum119 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum119 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum119 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9936, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum120 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum120 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum120 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9937, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135295) =
      [(9935, 2), (9936, 2), (9937, 2)])

/-- Fully split scalar CSR row 135296, above 104651. -/
theorem row_135296 : ordinaryPi (FullData.A.row (135296 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 104651) := ⟨Elkies28.K28R049.datum139.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135296 : Fin 149155) 104651
    Elkies28.K28R049.datum139.translatedRoot Elkies28.K28R049.datum140.translatedRoot Elkies28.K28R049.datum141.translatedRoot
    Elkies28.K28R049.datum139.exponent Elkies28.K28R049.datum140.exponent Elkies28.K28R049.datum141.exponent
    Elkies28.K28R049.datum139.root Elkies28.K28R049.datum140.root Elkies28.K28R049.datum141.root
    9956 9957 9958
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum139 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum139 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum139 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9956, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum140 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum140 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum140 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9957, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum141 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum141 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum141 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9958, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135296) =
      [(9956, 2), (9957, 2), (9958, 2)])

/-- Fully split scalar CSR row 135297, above 104659. -/
theorem row_135297 : ordinaryPi (FullData.A.row (135297 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 104659) := ⟨Elkies28.K28R049.datum142.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135297 : Fin 149155) 104659
    Elkies28.K28R049.datum142.translatedRoot Elkies28.K28R049.datum143.translatedRoot Elkies28.K28R049.datum144.translatedRoot
    Elkies28.K28R049.datum142.exponent Elkies28.K28R049.datum143.exponent Elkies28.K28R049.datum144.exponent
    Elkies28.K28R049.datum142.root Elkies28.K28R049.datum143.root Elkies28.K28R049.datum144.root
    9959 9960 9961
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum142 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum142 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum142 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9959, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum143 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum143 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum143 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9960, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum144 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum144 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum144 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9961, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135297) =
      [(9959, 2), (9960, 2), (9961, 2)])

/-- Fully split scalar CSR row 135298, above 104683. -/
theorem row_135298 : ordinaryPi (FullData.A.row (135298 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 104683) := ⟨Elkies28.K28R049.datum146.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135298 : Fin 149155) 104683
    Elkies28.K28R049.datum146.translatedRoot Elkies28.K28R049.datum147.translatedRoot Elkies28.K28R049.datum148.translatedRoot
    Elkies28.K28R049.datum146.exponent Elkies28.K28R049.datum147.exponent Elkies28.K28R049.datum148.exponent
    Elkies28.K28R049.datum146.root Elkies28.K28R049.datum147.root Elkies28.K28R049.datum148.root
    9963 9964 9965
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum146 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum146 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum146 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9963, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum147 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum147 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum147 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9964, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum148 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum148 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum148 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9965, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135298) =
      [(9963, 2), (9964, 2), (9965, 2)])

/-- Fully split scalar CSR row 135299, above 104693. -/
theorem row_135299 : ordinaryPi (FullData.A.row (135299 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 104693) := ⟨Elkies28.K28R049.datum149.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135299 : Fin 149155) 104693
    Elkies28.K28R049.datum149.translatedRoot Elkies28.K28R049.datum150.translatedRoot Elkies28.K28R049.datum151.translatedRoot
    Elkies28.K28R049.datum149.exponent Elkies28.K28R049.datum150.exponent Elkies28.K28R049.datum151.exponent
    Elkies28.K28R049.datum149.root Elkies28.K28R049.datum150.root Elkies28.K28R049.datum151.root
    9966 9967 9968
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum149 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum149 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum149 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9966, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum150 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum150 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum150 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9967, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum151 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum151 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum151 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9968, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135299) =
      [(9966, 2), (9967, 2), (9968, 2)])

/-- Fully split scalar CSR row 135300, above 104729. -/
theorem row_135300 : ordinaryPi (FullData.A.row (135300 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 104729) := ⟨Elkies28.K28R049.datum154.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135300 : Fin 149155) 104729
    Elkies28.K28R049.datum154.translatedRoot Elkies28.K28R049.datum155.translatedRoot Elkies28.K28R049.datum156.translatedRoot
    Elkies28.K28R049.datum154.exponent Elkies28.K28R049.datum155.exponent Elkies28.K28R049.datum156.exponent
    Elkies28.K28R049.datum154.root Elkies28.K28R049.datum155.root Elkies28.K28R049.datum156.root
    9971 9972 9973
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum154 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum154 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum154 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9971, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum155 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum155 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum155 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9972, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum156 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum156 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum156 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9973, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135300) =
      [(9971, 2), (9972, 2), (9973, 2)])

/-- Fully split scalar CSR row 135301, above 104803. -/
theorem row_135301 : ordinaryPi (FullData.A.row (135301 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 104803) := ⟨Elkies28.K28R049.datum163.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135301 : Fin 149155) 104803
    Elkies28.K28R049.datum163.translatedRoot Elkies28.K28R049.datum164.translatedRoot Elkies28.K28R049.datum165.translatedRoot
    Elkies28.K28R049.datum163.exponent Elkies28.K28R049.datum164.exponent Elkies28.K28R049.datum165.exponent
    Elkies28.K28R049.datum163.root Elkies28.K28R049.datum164.root Elkies28.K28R049.datum165.root
    9980 9981 9982
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum163 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum163 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum163 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9980, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum164 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum164 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum164 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9981, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum165 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum165 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum165 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9982, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135301) =
      [(9980, 2), (9981, 2), (9982, 2)])

/-- Fully split scalar CSR row 135302, above 104849. -/
theorem row_135302 : ordinaryPi (FullData.A.row (135302 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 104849) := ⟨Elkies28.K28R049.datum167.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135302 : Fin 149155) 104849
    Elkies28.K28R049.datum167.translatedRoot Elkies28.K28R049.datum168.translatedRoot Elkies28.K28R049.datum169.translatedRoot
    Elkies28.K28R049.datum167.exponent Elkies28.K28R049.datum168.exponent Elkies28.K28R049.datum169.exponent
    Elkies28.K28R049.datum167.root Elkies28.K28R049.datum168.root Elkies28.K28R049.datum169.root
    9984 9985 9986
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum167 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum167 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum167 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9984, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum168 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum168 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum168 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9985, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum169 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum169 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum169 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9986, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135302) =
      [(9984, 2), (9985, 2), (9986, 2)])

/-- Fully split scalar CSR row 135303, above 104987. -/
theorem row_135303 : ordinaryPi (FullData.A.row (135303 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 104987) := ⟨Elkies28.K28R049.datum178.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135303 : Fin 149155) 104987
    Elkies28.K28R049.datum178.translatedRoot Elkies28.K28R049.datum179.translatedRoot Elkies28.K28R049.datum180.translatedRoot
    Elkies28.K28R049.datum178.exponent Elkies28.K28R049.datum179.exponent Elkies28.K28R049.datum180.exponent
    Elkies28.K28R049.datum178.root Elkies28.K28R049.datum179.root Elkies28.K28R049.datum180.root
    9995 9996 9997
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum178 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum178 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum178 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9995, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum179 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum179 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum179 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9996, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum180 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum180 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum180 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9997, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135303) =
      [(9995, 2), (9996, 2), (9997, 2)])

/-- Fully split scalar CSR row 135304, above 104999. -/
theorem row_135304 : ordinaryPi (FullData.A.row (135304 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 104999) := ⟨Elkies28.K28R049.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135304 : Fin 149155) 104999
    Elkies28.K28R049.datum181.translatedRoot Elkies28.K28R049.datum182.translatedRoot Elkies28.K28R049.datum183.translatedRoot
    Elkies28.K28R049.datum181.exponent Elkies28.K28R049.datum182.exponent Elkies28.K28R049.datum183.exponent
    Elkies28.K28R049.datum181.root Elkies28.K28R049.datum182.root Elkies28.K28R049.datum183.root
    9998 9999 10000
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum181 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum181 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum181 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9998, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum182 ∈ Elkies28.K28C049.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum182 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum182 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9999, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum183 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum183 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum183 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10000, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135304) =
      [(9998, 2), (9999, 2), (10000, 2)])

/-- Fully split scalar CSR row 135305, above 105037. -/
theorem row_135305 : ordinaryPi (FullData.A.row (135305 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 105037) := ⟨Elkies28.K28R049.datum187.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135305 : Fin 149155) 105037
    Elkies28.K28R049.datum187.translatedRoot Elkies28.K28R049.datum188.translatedRoot Elkies28.K28R049.datum189.translatedRoot
    Elkies28.K28R049.datum187.exponent Elkies28.K28R049.datum188.exponent Elkies28.K28R049.datum189.exponent
    Elkies28.K28R049.datum187.root Elkies28.K28R049.datum188.root Elkies28.K28R049.datum189.root
    10004 10005 10006
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum187 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum187 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum187 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10004, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum188 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum188 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum188 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10005, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum189 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum189 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum189 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10006, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135305) =
      [(10004, 2), (10005, 2), (10006, 2)])

/-- Fully split scalar CSR row 135306, above 105167. -/
theorem row_135306 : ordinaryPi (FullData.A.row (135306 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 105167) := ⟨Elkies28.K28R049.datum194.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135306 : Fin 149155) 105167
    Elkies28.K28R049.datum194.translatedRoot Elkies28.K28R049.datum195.translatedRoot Elkies28.K28R049.datum196.translatedRoot
    Elkies28.K28R049.datum194.exponent Elkies28.K28R049.datum195.exponent Elkies28.K28R049.datum196.exponent
    Elkies28.K28R049.datum194.root Elkies28.K28R049.datum195.root Elkies28.K28R049.datum196.root
    10011 10012 10013
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum194 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum194 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum194 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10011, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum195 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum195 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum195 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10012, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum196 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum196 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum196 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R049.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10013, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135306) =
      [(10011, 2), (10012, 2), (10013, 2)])

/-- Fully split scalar CSR row 135307, above 105253. -/
theorem row_135307 : ordinaryPi (FullData.A.row (135307 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 105253) := ⟨Elkies28.K28R050.datum002.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135307 : Fin 149155) 105253
    Elkies28.K28R050.datum002.translatedRoot Elkies28.K28R050.datum003.translatedRoot Elkies28.K28R050.datum004.translatedRoot
    Elkies28.K28R050.datum002.exponent Elkies28.K28R050.datum003.exponent Elkies28.K28R050.datum004.exponent
    Elkies28.K28R050.datum002.root Elkies28.K28R050.datum003.root Elkies28.K28R050.datum004.root
    10019 10020 10021
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum002 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum002 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum002 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10019, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum003 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum003 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum003 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10020, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum004 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum004 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum004 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10021, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135307) =
      [(10019, 2), (10020, 2), (10021, 2)])

/-- Fully split scalar CSR row 135308, above 105263. -/
theorem row_135308 : ordinaryPi (FullData.A.row (135308 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 105263) := ⟨Elkies28.K28R050.datum005.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135308 : Fin 149155) 105263
    Elkies28.K28R050.datum005.translatedRoot Elkies28.K28R050.datum006.translatedRoot Elkies28.K28R050.datum007.translatedRoot
    Elkies28.K28R050.datum005.exponent Elkies28.K28R050.datum006.exponent Elkies28.K28R050.datum007.exponent
    Elkies28.K28R050.datum005.root Elkies28.K28R050.datum006.root Elkies28.K28R050.datum007.root
    10022 10023 10024
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum005 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum005 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum005 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10022, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum006 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum006 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum006 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10023, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum007 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum007 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum007 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10024, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135308) =
      [(10022, 2), (10023, 2), (10024, 2)])

/-- Fully split scalar CSR row 135309, above 105563. -/
theorem row_135309 : ordinaryPi (FullData.A.row (135309 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 105563) := ⟨Elkies28.K28R050.datum028.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135309 : Fin 149155) 105563
    Elkies28.K28R050.datum028.translatedRoot Elkies28.K28R050.datum029.translatedRoot Elkies28.K28R050.datum030.translatedRoot
    Elkies28.K28R050.datum028.exponent Elkies28.K28R050.datum029.exponent Elkies28.K28R050.datum030.exponent
    Elkies28.K28R050.datum028.root Elkies28.K28R050.datum029.root Elkies28.K28R050.datum030.root
    10045 10046 10047
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum028 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum028 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum028 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10045, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum029 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum029 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum029 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10046, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum030 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum030 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum030 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10047, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135309) =
      [(10045, 2), (10046, 2), (10047, 2)])

/-- Fully split scalar CSR row 135310, above 105613. -/
theorem row_135310 : ordinaryPi (FullData.A.row (135310 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 105613) := ⟨Elkies28.K28R050.datum033.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135310 : Fin 149155) 105613
    Elkies28.K28R050.datum033.translatedRoot Elkies28.K28R050.datum034.translatedRoot Elkies28.K28R050.datum035.translatedRoot
    Elkies28.K28R050.datum033.exponent Elkies28.K28R050.datum034.exponent Elkies28.K28R050.datum035.exponent
    Elkies28.K28R050.datum033.root Elkies28.K28R050.datum034.root Elkies28.K28R050.datum035.root
    10050 10051 10052
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum033 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum033 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum033 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10050, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum034 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum034 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum034 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10051, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum035 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum035 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum035 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10052, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135310) =
      [(10050, 2), (10051, 2), (10052, 2)])

/-- Fully split scalar CSR row 135311, above 105649. -/
theorem row_135311 : ordinaryPi (FullData.A.row (135311 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 105649) := ⟨Elkies28.K28R050.datum037.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135311 : Fin 149155) 105649
    Elkies28.K28R050.datum037.translatedRoot Elkies28.K28R050.datum038.translatedRoot Elkies28.K28R050.datum039.translatedRoot
    Elkies28.K28R050.datum037.exponent Elkies28.K28R050.datum038.exponent Elkies28.K28R050.datum039.exponent
    Elkies28.K28R050.datum037.root Elkies28.K28R050.datum038.root Elkies28.K28R050.datum039.root
    10054 10055 10056
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum037 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum037 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum037 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10054, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum038 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum038 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum038 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10055, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum039 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum039 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum039 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10056, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135311) =
      [(10054, 2), (10055, 2), (10056, 2)])

/-- Fully split scalar CSR row 135312, above 105667. -/
theorem row_135312 : ordinaryPi (FullData.A.row (135312 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 105667) := ⟨Elkies28.K28R050.datum040.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135312 : Fin 149155) 105667
    Elkies28.K28R050.datum040.translatedRoot Elkies28.K28R050.datum041.translatedRoot Elkies28.K28R050.datum042.translatedRoot
    Elkies28.K28R050.datum040.exponent Elkies28.K28R050.datum041.exponent Elkies28.K28R050.datum042.exponent
    Elkies28.K28R050.datum040.root Elkies28.K28R050.datum041.root Elkies28.K28R050.datum042.root
    10057 10058 10059
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum040 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum040 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum040 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10057, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum041 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum041 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum041 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10058, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum042 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum042 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum042 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10059, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135312) =
      [(10057, 2), (10058, 2), (10059, 2)])

/-- Fully split scalar CSR row 135313, above 105727. -/
theorem row_135313 : ordinaryPi (FullData.A.row (135313 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 105727) := ⟨Elkies28.K28R050.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135313 : Fin 149155) 105727
    Elkies28.K28R050.datum046.translatedRoot Elkies28.K28R050.datum047.translatedRoot Elkies28.K28R050.datum048.translatedRoot
    Elkies28.K28R050.datum046.exponent Elkies28.K28R050.datum047.exponent Elkies28.K28R050.datum048.exponent
    Elkies28.K28R050.datum046.root Elkies28.K28R050.datum047.root Elkies28.K28R050.datum048.root
    10063 10064 10065
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum046 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum046 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum046 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10063, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum047 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum047 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum047 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10064, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum048 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum048 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum048 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10065, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135313) =
      [(10063, 2), (10064, 2), (10065, 2)])

/-- Fully split scalar CSR row 135314, above 105751. -/
theorem row_135314 : ordinaryPi (FullData.A.row (135314 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 105751) := ⟨Elkies28.K28R050.datum050.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135314 : Fin 149155) 105751
    Elkies28.K28R050.datum050.translatedRoot Elkies28.K28R050.datum051.translatedRoot Elkies28.K28R050.datum052.translatedRoot
    Elkies28.K28R050.datum050.exponent Elkies28.K28R050.datum051.exponent Elkies28.K28R050.datum052.exponent
    Elkies28.K28R050.datum050.root Elkies28.K28R050.datum051.root Elkies28.K28R050.datum052.root
    10067 10068 10069
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum050 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum050 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum050 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10067, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum051 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum051 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum051 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10068, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum052 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum052 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum052 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10069, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135314) =
      [(10067, 2), (10068, 2), (10069, 2)])

/-- Fully split scalar CSR row 135315, above 105769. -/
theorem row_135315 : ordinaryPi (FullData.A.row (135315 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 105769) := ⟨Elkies28.K28R050.datum053.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135315 : Fin 149155) 105769
    Elkies28.K28R050.datum053.translatedRoot Elkies28.K28R050.datum054.translatedRoot Elkies28.K28R050.datum055.translatedRoot
    Elkies28.K28R050.datum053.exponent Elkies28.K28R050.datum054.exponent Elkies28.K28R050.datum055.exponent
    Elkies28.K28R050.datum053.root Elkies28.K28R050.datum054.root Elkies28.K28R050.datum055.root
    10070 10071 10072
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum053 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum053 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum053 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum054 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum054 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum054 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10071, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum055 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum055 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum055 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10072, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135315) =
      [(10070, 2), (10071, 2), (10072, 2)])

/-- Fully split scalar CSR row 135316, above 105817. -/
theorem row_135316 : ordinaryPi (FullData.A.row (135316 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 105817) := ⟨Elkies28.K28R050.datum056.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135316 : Fin 149155) 105817
    Elkies28.K28R050.datum056.translatedRoot Elkies28.K28R050.datum057.translatedRoot Elkies28.K28R050.datum058.translatedRoot
    Elkies28.K28R050.datum056.exponent Elkies28.K28R050.datum057.exponent Elkies28.K28R050.datum058.exponent
    Elkies28.K28R050.datum056.root Elkies28.K28R050.datum057.root Elkies28.K28R050.datum058.root
    10073 10074 10075
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum056 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum056 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum056 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10073, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum057 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum057 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum057 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10074, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum058 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum058 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum058 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10075, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135316) =
      [(10073, 2), (10074, 2), (10075, 2)])

/-- Fully split scalar CSR row 135317, above 105907. -/
theorem row_135317 : ordinaryPi (FullData.A.row (135317 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 105907) := ⟨Elkies28.K28R050.datum063.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135317 : Fin 149155) 105907
    Elkies28.K28R050.datum063.translatedRoot Elkies28.K28R050.datum064.translatedRoot Elkies28.K28R050.datum065.translatedRoot
    Elkies28.K28R050.datum063.exponent Elkies28.K28R050.datum064.exponent Elkies28.K28R050.datum065.exponent
    Elkies28.K28R050.datum063.root Elkies28.K28R050.datum064.root Elkies28.K28R050.datum065.root
    10080 10081 10082
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum063 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum063 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum063 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10080, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum064 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum064 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum064 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10081, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum065 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum065 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum065 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10082, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135317) =
      [(10080, 2), (10081, 2), (10082, 2)])

/-- Fully split scalar CSR row 135318, above 105953. -/
theorem row_135318 : ordinaryPi (FullData.A.row (135318 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 105953) := ⟨Elkies28.K28R050.datum069.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135318 : Fin 149155) 105953
    Elkies28.K28R050.datum069.translatedRoot Elkies28.K28R050.datum070.translatedRoot Elkies28.K28R050.datum071.translatedRoot
    Elkies28.K28R050.datum069.exponent Elkies28.K28R050.datum070.exponent Elkies28.K28R050.datum071.exponent
    Elkies28.K28R050.datum069.root Elkies28.K28R050.datum070.root Elkies28.K28R050.datum071.root
    10086 10087 10088
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum069 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum069 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum069 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum070 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum070 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum070 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10087, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum071 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum071 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum071 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10088, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135318) =
      [(10086, 2), (10087, 2), (10088, 2)])

/-- Fully split scalar CSR row 135319, above 105983. -/
theorem row_135319 : ordinaryPi (FullData.A.row (135319 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 105983) := ⟨Elkies28.K28R050.datum074.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135319 : Fin 149155) 105983
    Elkies28.K28R050.datum074.translatedRoot Elkies28.K28R050.datum075.translatedRoot Elkies28.K28R050.datum076.translatedRoot
    Elkies28.K28R050.datum074.exponent Elkies28.K28R050.datum075.exponent Elkies28.K28R050.datum076.exponent
    Elkies28.K28R050.datum074.root Elkies28.K28R050.datum075.root Elkies28.K28R050.datum076.root
    10091 10092 10093
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum074 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum074 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum074 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum075 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum075 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum075 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10092, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum076 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum076 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum076 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10093, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135319) =
      [(10091, 2), (10092, 2), (10093, 2)])

/-- Fully split scalar CSR row 135320, above 106013. -/
theorem row_135320 : ordinaryPi (FullData.A.row (135320 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 106013) := ⟨Elkies28.K28R050.datum077.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135320 : Fin 149155) 106013
    Elkies28.K28R050.datum077.translatedRoot Elkies28.K28R050.datum078.translatedRoot Elkies28.K28R050.datum079.translatedRoot
    Elkies28.K28R050.datum077.exponent Elkies28.K28R050.datum078.exponent Elkies28.K28R050.datum079.exponent
    Elkies28.K28R050.datum077.root Elkies28.K28R050.datum078.root Elkies28.K28R050.datum079.root
    10094 10095 10096
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum077 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum077 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum077 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10094, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum078 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum078 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum078 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10095, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum079 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum079 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum079 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10096, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135320) =
      [(10094, 2), (10095, 2), (10096, 2)])

/-- Fully split scalar CSR row 135321, above 106279. -/
theorem row_135321 : ordinaryPi (FullData.A.row (135321 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 106279) := ⟨Elkies28.K28R050.datum091.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135321 : Fin 149155) 106279
    Elkies28.K28R050.datum091.translatedRoot Elkies28.K28R050.datum092.translatedRoot Elkies28.K28R050.datum093.translatedRoot
    Elkies28.K28R050.datum091.exponent Elkies28.K28R050.datum092.exponent Elkies28.K28R050.datum093.exponent
    Elkies28.K28R050.datum091.root Elkies28.K28R050.datum092.root Elkies28.K28R050.datum093.root
    10108 10109 10110
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum091 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum091 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum091 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10108, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum092 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum092 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum092 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10109, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum093 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum093 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum093 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10110, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135321) =
      [(10108, 2), (10109, 2), (10110, 2)])

/-- Fully split scalar CSR row 135322, above 106297. -/
theorem row_135322 : ordinaryPi (FullData.A.row (135322 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 106297) := ⟨Elkies28.K28R050.datum095.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135322 : Fin 149155) 106297
    Elkies28.K28R050.datum095.translatedRoot Elkies28.K28R050.datum096.translatedRoot Elkies28.K28R050.datum097.translatedRoot
    Elkies28.K28R050.datum095.exponent Elkies28.K28R050.datum096.exponent Elkies28.K28R050.datum097.exponent
    Elkies28.K28R050.datum095.root Elkies28.K28R050.datum096.root Elkies28.K28R050.datum097.root
    10112 10113 10114
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum095 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum095 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum095 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10112, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum096 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum096 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum096 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10113, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum097 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum097 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum097 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10114, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135322) =
      [(10112, 2), (10113, 2), (10114, 2)])

/-- Fully split scalar CSR row 135323, above 106363. -/
theorem row_135323 : ordinaryPi (FullData.A.row (135323 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 106363) := ⟨Elkies28.K28R050.datum101.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135323 : Fin 149155) 106363
    Elkies28.K28R050.datum101.translatedRoot Elkies28.K28R050.datum102.translatedRoot Elkies28.K28R050.datum103.translatedRoot
    Elkies28.K28R050.datum101.exponent Elkies28.K28R050.datum102.exponent Elkies28.K28R050.datum103.exponent
    Elkies28.K28R050.datum101.root Elkies28.K28R050.datum102.root Elkies28.K28R050.datum103.root
    10118 10119 10120
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum101 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum101 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum101 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10118, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum102 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum102 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum102 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10119, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum103 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum103 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum103 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10120, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135323) =
      [(10118, 2), (10119, 2), (10120, 2)])

/-- Fully split scalar CSR row 135324, above 106411. -/
theorem row_135324 : ordinaryPi (FullData.A.row (135324 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 106411) := ⟨Elkies28.K28R050.datum105.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135324 : Fin 149155) 106411
    Elkies28.K28R050.datum105.translatedRoot Elkies28.K28R050.datum106.translatedRoot Elkies28.K28R050.datum107.translatedRoot
    Elkies28.K28R050.datum105.exponent Elkies28.K28R050.datum106.exponent Elkies28.K28R050.datum107.exponent
    Elkies28.K28R050.datum105.root Elkies28.K28R050.datum106.root Elkies28.K28R050.datum107.root
    10122 10123 10124
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum105 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum105 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum105 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10122, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum106 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum106 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum106 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10123, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum107 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum107 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum107 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10124, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135324) =
      [(10122, 2), (10123, 2), (10124, 2)])

/-- Fully split scalar CSR row 135325, above 106591. -/
theorem row_135325 : ordinaryPi (FullData.A.row (135325 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 106591) := ⟨Elkies28.K28R050.datum117.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135325 : Fin 149155) 106591
    Elkies28.K28R050.datum117.translatedRoot Elkies28.K28R050.datum118.translatedRoot Elkies28.K28R050.datum119.translatedRoot
    Elkies28.K28R050.datum117.exponent Elkies28.K28R050.datum118.exponent Elkies28.K28R050.datum119.exponent
    Elkies28.K28R050.datum117.root Elkies28.K28R050.datum118.root Elkies28.K28R050.datum119.root
    10134 10135 10136
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum117 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum117 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum117 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10134, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum118 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum118 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum118 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10135, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum119 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum119 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum119 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10136, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135325) =
      [(10134, 2), (10135, 2), (10136, 2)])

/-- Fully split scalar CSR row 135326, above 106693. -/
theorem row_135326 : ordinaryPi (FullData.A.row (135326 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 106693) := ⟨Elkies28.K28R050.datum126.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135326 : Fin 149155) 106693
    Elkies28.K28R050.datum126.translatedRoot Elkies28.K28R050.datum127.translatedRoot Elkies28.K28R050.datum128.translatedRoot
    Elkies28.K28R050.datum126.exponent Elkies28.K28R050.datum127.exponent Elkies28.K28R050.datum128.exponent
    Elkies28.K28R050.datum126.root Elkies28.K28R050.datum127.root Elkies28.K28R050.datum128.root
    10143 10144 10145
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum126 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum126 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum126 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10143, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum127 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum127 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum127 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10144, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum128 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum128 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum128 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10145, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135326) =
      [(10143, 2), (10144, 2), (10145, 2)])

/-- Fully split scalar CSR row 135327, above 106787. -/
theorem row_135327 : ordinaryPi (FullData.A.row (135327 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 106787) := ⟨Elkies28.K28R050.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135327 : Fin 149155) 106787
    Elkies28.K28R050.datum134.translatedRoot Elkies28.K28R050.datum135.translatedRoot Elkies28.K28R050.datum136.translatedRoot
    Elkies28.K28R050.datum134.exponent Elkies28.K28R050.datum135.exponent Elkies28.K28R050.datum136.exponent
    Elkies28.K28R050.datum134.root Elkies28.K28R050.datum135.root Elkies28.K28R050.datum136.root
    10151 10152 10153
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum134 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum134 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum134 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10151, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum135 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum135 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum135 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10152, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum136 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum136 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum136 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10153, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135327) =
      [(10151, 2), (10152, 2), (10153, 2)])

/-- Fully split scalar CSR row 135328, above 106801. -/
theorem row_135328 : ordinaryPi (FullData.A.row (135328 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 106801) := ⟨Elkies28.K28R050.datum137.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135328 : Fin 149155) 106801
    Elkies28.K28R050.datum137.translatedRoot Elkies28.K28R050.datum138.translatedRoot Elkies28.K28R050.datum139.translatedRoot
    Elkies28.K28R050.datum137.exponent Elkies28.K28R050.datum138.exponent Elkies28.K28R050.datum139.exponent
    Elkies28.K28R050.datum137.root Elkies28.K28R050.datum138.root Elkies28.K28R050.datum139.root
    10154 10155 10156
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum137 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum137 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum137 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10154, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum138 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum138 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum138 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10155, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum139 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum139 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum139 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10156, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135328) =
      [(10154, 2), (10155, 2), (10156, 2)])

/-- Fully split scalar CSR row 135329, above 106823. -/
theorem row_135329 : ordinaryPi (FullData.A.row (135329 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 106823) := ⟨Elkies28.K28R050.datum140.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135329 : Fin 149155) 106823
    Elkies28.K28R050.datum140.translatedRoot Elkies28.K28R050.datum141.translatedRoot Elkies28.K28R050.datum142.translatedRoot
    Elkies28.K28R050.datum140.exponent Elkies28.K28R050.datum141.exponent Elkies28.K28R050.datum142.exponent
    Elkies28.K28R050.datum140.root Elkies28.K28R050.datum141.root Elkies28.K28R050.datum142.root
    10157 10158 10159
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum140 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum140 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum140 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10157, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum141 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum141 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum141 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10158, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum142 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum142 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum142 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10159, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135329) =
      [(10157, 2), (10158, 2), (10159, 2)])

/-- Fully split scalar CSR row 135330, above 106937. -/
theorem row_135330 : ordinaryPi (FullData.A.row (135330 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 106937) := ⟨Elkies28.K28R050.datum151.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135330 : Fin 149155) 106937
    Elkies28.K28R050.datum151.translatedRoot Elkies28.K28R050.datum152.translatedRoot Elkies28.K28R050.datum153.translatedRoot
    Elkies28.K28R050.datum151.exponent Elkies28.K28R050.datum152.exponent Elkies28.K28R050.datum153.exponent
    Elkies28.K28R050.datum151.root Elkies28.K28R050.datum152.root Elkies28.K28R050.datum153.root
    10168 10169 10170
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum151 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum151 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum151 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10168, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum152 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum152 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum152 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10169, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum153 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum153 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum153 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10170, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135330) =
      [(10168, 2), (10169, 2), (10170, 2)])

/-- Fully split scalar CSR row 135331, above 106961. -/
theorem row_135331 : ordinaryPi (FullData.A.row (135331 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 106961) := ⟨Elkies28.K28R050.datum154.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135331 : Fin 149155) 106961
    Elkies28.K28R050.datum154.translatedRoot Elkies28.K28R050.datum155.translatedRoot Elkies28.K28R050.datum156.translatedRoot
    Elkies28.K28R050.datum154.exponent Elkies28.K28R050.datum155.exponent Elkies28.K28R050.datum156.exponent
    Elkies28.K28R050.datum154.root Elkies28.K28R050.datum155.root Elkies28.K28R050.datum156.root
    10171 10172 10173
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum154 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum154 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum154 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10171, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum155 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum155 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum155 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10172, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum156 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum156 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum156 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10173, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135331) =
      [(10171, 2), (10172, 2), (10173, 2)])

/-- Fully split scalar CSR row 135332, above 106979. -/
theorem row_135332 : ordinaryPi (FullData.A.row (135332 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 106979) := ⟨Elkies28.K28R050.datum158.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135332 : Fin 149155) 106979
    Elkies28.K28R050.datum158.translatedRoot Elkies28.K28R050.datum159.translatedRoot Elkies28.K28R050.datum160.translatedRoot
    Elkies28.K28R050.datum158.exponent Elkies28.K28R050.datum159.exponent Elkies28.K28R050.datum160.exponent
    Elkies28.K28R050.datum158.root Elkies28.K28R050.datum159.root Elkies28.K28R050.datum160.root
    10175 10176 10177
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum158 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum158 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum158 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10175, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum159 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum159 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum159 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10176, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum160 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum160 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum160 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10177, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135332) =
      [(10175, 2), (10176, 2), (10177, 2)])

/-- Fully split scalar CSR row 135333, above 107071. -/
theorem row_135333 : ordinaryPi (FullData.A.row (135333 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 107071) := ⟨Elkies28.K28R050.datum164.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135333 : Fin 149155) 107071
    Elkies28.K28R050.datum164.translatedRoot Elkies28.K28R050.datum165.translatedRoot Elkies28.K28R050.datum166.translatedRoot
    Elkies28.K28R050.datum164.exponent Elkies28.K28R050.datum165.exponent Elkies28.K28R050.datum166.exponent
    Elkies28.K28R050.datum164.root Elkies28.K28R050.datum165.root Elkies28.K28R050.datum166.root
    10181 10182 10183
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum164 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum164 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum164 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10181, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum165 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum165 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum165 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10182, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum166 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum166 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum166 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10183, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135333) =
      [(10181, 2), (10182, 2), (10183, 2)])

/-- Fully split scalar CSR row 135334, above 107251. -/
theorem row_135334 : ordinaryPi (FullData.A.row (135334 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 107251) := ⟨Elkies28.K28R050.datum175.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135334 : Fin 149155) 107251
    Elkies28.K28R050.datum175.translatedRoot Elkies28.K28R050.datum176.translatedRoot Elkies28.K28R050.datum177.translatedRoot
    Elkies28.K28R050.datum175.exponent Elkies28.K28R050.datum176.exponent Elkies28.K28R050.datum177.exponent
    Elkies28.K28R050.datum175.root Elkies28.K28R050.datum176.root Elkies28.K28R050.datum177.root
    10192 10193 10194
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum175 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum175 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum175 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10192, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum176 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum176 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum176 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10193, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum177 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum177 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum177 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10194, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135334) =
      [(10192, 2), (10193, 2), (10194, 2)])

/-- Fully split scalar CSR row 135335, above 107279. -/
theorem row_135335 : ordinaryPi (FullData.A.row (135335 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 107279) := ⟨Elkies28.K28R050.datum179.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135335 : Fin 149155) 107279
    Elkies28.K28R050.datum179.translatedRoot Elkies28.K28R050.datum180.translatedRoot Elkies28.K28R050.datum181.translatedRoot
    Elkies28.K28R050.datum179.exponent Elkies28.K28R050.datum180.exponent Elkies28.K28R050.datum181.exponent
    Elkies28.K28R050.datum179.root Elkies28.K28R050.datum180.root Elkies28.K28R050.datum181.root
    10196 10197 10198
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum179 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum179 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum179 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum180 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum180 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum180 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10197, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum181 ∈ Elkies28.K28C050.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum181 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum181 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10198, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135335) =
      [(10196, 2), (10197, 2), (10198, 2)])

/-- Fully split scalar CSR row 135336, above 107621. -/
theorem row_135336 : ordinaryPi (FullData.A.row (135336 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 107621) := ⟨Elkies28.K28R050.datum193.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135336 : Fin 149155) 107621
    Elkies28.K28R050.datum193.translatedRoot Elkies28.K28R050.datum194.translatedRoot Elkies28.K28R050.datum195.translatedRoot
    Elkies28.K28R050.datum193.exponent Elkies28.K28R050.datum194.exponent Elkies28.K28R050.datum195.exponent
    Elkies28.K28R050.datum193.root Elkies28.K28R050.datum194.root Elkies28.K28R050.datum195.root
    10210 10211 10212
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum193 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum193 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum193 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10210, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum194 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum194 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum194 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10211, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum195 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum195 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum195 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10212, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135336) =
      [(10210, 2), (10211, 2), (10212, 2)])

/-- Fully split scalar CSR row 135337, above 107699. -/
theorem row_135337 : ordinaryPi (FullData.A.row (135337 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 107699) := ⟨Elkies28.K28R051.datum000.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135337 : Fin 149155) 107699
    Elkies28.K28R051.datum000.translatedRoot Elkies28.K28R051.datum001.translatedRoot Elkies28.K28R051.datum002.translatedRoot
    Elkies28.K28R051.datum000.exponent Elkies28.K28R051.datum001.exponent Elkies28.K28R051.datum002.exponent
    Elkies28.K28R051.datum000.root Elkies28.K28R051.datum001.root Elkies28.K28R051.datum002.root
    10217 10218 10219
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum000 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum000 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum000 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum001 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum001 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum001 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10218, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum002 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum002 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum002 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10219, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135337) =
      [(10217, 2), (10218, 2), (10219, 2)])

/-- Fully split scalar CSR row 135338, above 107741. -/
theorem row_135338 : ordinaryPi (FullData.A.row (135338 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 107741) := ⟨Elkies28.K28R051.datum005.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135338 : Fin 149155) 107741
    Elkies28.K28R051.datum005.translatedRoot Elkies28.K28R051.datum006.translatedRoot Elkies28.K28R051.datum007.translatedRoot
    Elkies28.K28R051.datum005.exponent Elkies28.K28R051.datum006.exponent Elkies28.K28R051.datum007.exponent
    Elkies28.K28R051.datum005.root Elkies28.K28R051.datum006.root Elkies28.K28R051.datum007.root
    10222 10223 10224
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum005 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum005 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum005 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10222, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum006 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum006 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum006 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10223, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum007 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum007 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum007 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10224, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135338) =
      [(10222, 2), (10223, 2), (10224, 2)])

/-- Fully split scalar CSR row 135339, above 107777. -/
theorem row_135339 : ordinaryPi (FullData.A.row (135339 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 107777) := ⟨Elkies28.K28R051.datum010.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135339 : Fin 149155) 107777
    Elkies28.K28R051.datum010.translatedRoot Elkies28.K28R051.datum011.translatedRoot Elkies28.K28R051.datum012.translatedRoot
    Elkies28.K28R051.datum010.exponent Elkies28.K28R051.datum011.exponent Elkies28.K28R051.datum012.exponent
    Elkies28.K28R051.datum010.root Elkies28.K28R051.datum011.root Elkies28.K28R051.datum012.root
    10227 10228 10229
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum010 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum010 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum010 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10227, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum011 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum011 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum011 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10228, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum012 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum012 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum012 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10229, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135339) =
      [(10227, 2), (10228, 2), (10229, 2)])

/-- Fully split scalar CSR row 135340, above 107827. -/
theorem row_135340 : ordinaryPi (FullData.A.row (135340 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 107827) := ⟨Elkies28.K28R051.datum014.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135340 : Fin 149155) 107827
    Elkies28.K28R051.datum014.translatedRoot Elkies28.K28R051.datum015.translatedRoot Elkies28.K28R051.datum016.translatedRoot
    Elkies28.K28R051.datum014.exponent Elkies28.K28R051.datum015.exponent Elkies28.K28R051.datum016.exponent
    Elkies28.K28R051.datum014.root Elkies28.K28R051.datum015.root Elkies28.K28R051.datum016.root
    10231 10232 10233
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum014 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum014 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum014 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10231, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum015 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum015 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum015 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10232, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum016 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum016 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum016 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10233, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135340) =
      [(10231, 2), (10232, 2), (10233, 2)])

/-- Fully split scalar CSR row 135341, above 108107. -/
theorem row_135341 : ordinaryPi (FullData.A.row (135341 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 108107) := ⟨Elkies28.K28R051.datum032.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135341 : Fin 149155) 108107
    Elkies28.K28R051.datum032.translatedRoot Elkies28.K28R051.datum033.translatedRoot Elkies28.K28R051.datum034.translatedRoot
    Elkies28.K28R051.datum032.exponent Elkies28.K28R051.datum033.exponent Elkies28.K28R051.datum034.exponent
    Elkies28.K28R051.datum032.root Elkies28.K28R051.datum033.root Elkies28.K28R051.datum034.root
    10249 10250 10251
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum032 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum032 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum032 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10249, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum033 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum033 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum033 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10250, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum034 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum034 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum034 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10251, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135341) =
      [(10249, 2), (10250, 2), (10251, 2)])

/-- Fully split scalar CSR row 135342, above 108131. -/
theorem row_135342 : ordinaryPi (FullData.A.row (135342 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 108131) := ⟨Elkies28.K28R051.datum037.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135342 : Fin 149155) 108131
    Elkies28.K28R051.datum037.translatedRoot Elkies28.K28R051.datum038.translatedRoot Elkies28.K28R051.datum039.translatedRoot
    Elkies28.K28R051.datum037.exponent Elkies28.K28R051.datum038.exponent Elkies28.K28R051.datum039.exponent
    Elkies28.K28R051.datum037.root Elkies28.K28R051.datum038.root Elkies28.K28R051.datum039.root
    10254 10255 10256
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum037 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum037 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum037 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10254, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum038 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum038 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum038 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10255, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum039 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum039 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum039 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10256, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135342) =
      [(10254, 2), (10255, 2), (10256, 2)])

/-- Fully split scalar CSR row 135343, above 108203. -/
theorem row_135343 : ordinaryPi (FullData.A.row (135343 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 108203) := ⟨Elkies28.K28R051.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135343 : Fin 149155) 108203
    Elkies28.K28R051.datum046.translatedRoot Elkies28.K28R051.datum047.translatedRoot Elkies28.K28R051.datum048.translatedRoot
    Elkies28.K28R051.datum046.exponent Elkies28.K28R051.datum047.exponent Elkies28.K28R051.datum048.exponent
    Elkies28.K28R051.datum046.root Elkies28.K28R051.datum047.root Elkies28.K28R051.datum048.root
    10263 10264 10265
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum046 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum046 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum046 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10263, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum047 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum047 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum047 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10264, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum048 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum048 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum048 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10265, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135343) =
      [(10263, 2), (10264, 2), (10265, 2)])

/-- Fully split scalar CSR row 135344, above 108401. -/
theorem row_135344 : ordinaryPi (FullData.A.row (135344 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 108401) := ⟨Elkies28.K28R051.datum059.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135344 : Fin 149155) 108401
    Elkies28.K28R051.datum059.translatedRoot Elkies28.K28R051.datum060.translatedRoot Elkies28.K28R051.datum061.translatedRoot
    Elkies28.K28R051.datum059.exponent Elkies28.K28R051.datum060.exponent Elkies28.K28R051.datum061.exponent
    Elkies28.K28R051.datum059.root Elkies28.K28R051.datum060.root Elkies28.K28R051.datum061.root
    10276 10277 10278
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum059 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum059 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum059 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10276, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum060 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum060 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum060 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10277, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum061 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum061 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum061 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10278, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135344) =
      [(10276, 2), (10277, 2), (10278, 2)])

/-- Fully split scalar CSR row 135345, above 108413. -/
theorem row_135345 : ordinaryPi (FullData.A.row (135345 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 108413) := ⟨Elkies28.K28R051.datum062.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135345 : Fin 149155) 108413
    Elkies28.K28R051.datum062.translatedRoot Elkies28.K28R051.datum063.translatedRoot Elkies28.K28R051.datum064.translatedRoot
    Elkies28.K28R051.datum062.exponent Elkies28.K28R051.datum063.exponent Elkies28.K28R051.datum064.exponent
    Elkies28.K28R051.datum062.root Elkies28.K28R051.datum063.root Elkies28.K28R051.datum064.root
    10279 10280 10281
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum062 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum062 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum062 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10279, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum063 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum063 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum063 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10280, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum064 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum064 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum064 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10281, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135345) =
      [(10279, 2), (10280, 2), (10281, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
