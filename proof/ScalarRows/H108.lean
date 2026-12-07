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
/-- Fully split scalar CSR row 144446, above 816077. -/
theorem row_144446 : ordinaryPi (FullData.A.row (144446 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 816077) := ⟨Elkies28.K28Z017.datum463.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144446 : Fin 149155) 816077
    Elkies28.K28Z017.datum463.translatedRoot Elkies28.K28Z017.datum464.translatedRoot Elkies28.K28Z017.datum465.translatedRoot
    Elkies28.K28Z017.datum463.exponent Elkies28.K28Z017.datum464.exponent Elkies28.K28Z017.datum465.exponent
    Elkies28.K28Z017.datum463.root Elkies28.K28Z017.datum464.root Elkies28.K28Z017.datum465.root
    64880 64881 64882
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum463 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum463 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum463 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum463 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum463 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64880, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum464 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum464 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum464 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum464 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum464 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64881, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum465 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum465 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum465 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum465 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum465 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64882, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144446) =
      [(64880, 2), (64881, 2), (64882, 2)])

/-- Fully split scalar CSR row 144447, above 816091. -/
theorem row_144447 : ordinaryPi (FullData.A.row (144447 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 816091) := ⟨Elkies28.K28Z017.datum466.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144447 : Fin 149155) 816091
    Elkies28.K28Z017.datum466.translatedRoot Elkies28.K28Z017.datum467.translatedRoot Elkies28.K28Z017.datum468.translatedRoot
    Elkies28.K28Z017.datum466.exponent Elkies28.K28Z017.datum467.exponent Elkies28.K28Z017.datum468.exponent
    Elkies28.K28Z017.datum466.root Elkies28.K28Z017.datum467.root Elkies28.K28Z017.datum468.root
    64883 64884 64885
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum466 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum466 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum466 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum466 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum466 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64883, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum467 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum467 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum467 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum467 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum467 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64884, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum468 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum468 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum468 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum468 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum468 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64885, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144447) =
      [(64883, 2), (64884, 2), (64885, 2)])

/-- Fully split scalar CSR row 144448, above 816131. -/
theorem row_144448 : ordinaryPi (FullData.A.row (144448 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 816131) := ⟨Elkies28.K28Z017.datum470.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144448 : Fin 149155) 816131
    Elkies28.K28Z017.datum470.translatedRoot Elkies28.K28Z017.datum471.translatedRoot Elkies28.K28Z017.datum472.translatedRoot
    Elkies28.K28Z017.datum470.exponent Elkies28.K28Z017.datum471.exponent Elkies28.K28Z017.datum472.exponent
    Elkies28.K28Z017.datum470.root Elkies28.K28Z017.datum471.root Elkies28.K28Z017.datum472.root
    64887 64888 64889
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum470 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum470 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum470 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum470 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum470 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64887, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum471 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum471 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum471 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum471 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum471 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64888, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum472 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum472 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum472 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum472 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum472 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64889, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144448) =
      [(64887, 2), (64888, 2), (64889, 2)])

/-- Fully split scalar CSR row 144449, above 816161. -/
theorem row_144449 : ordinaryPi (FullData.A.row (144449 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 816161) := ⟨Elkies28.K28Z017.datum474.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144449 : Fin 149155) 816161
    Elkies28.K28Z017.datum474.translatedRoot Elkies28.K28Z017.datum475.translatedRoot Elkies28.K28Z017.datum476.translatedRoot
    Elkies28.K28Z017.datum474.exponent Elkies28.K28Z017.datum475.exponent Elkies28.K28Z017.datum476.exponent
    Elkies28.K28Z017.datum474.root Elkies28.K28Z017.datum475.root Elkies28.K28Z017.datum476.root
    64891 64892 64893
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum474 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum474 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum474 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum474 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum474 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64891, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum475 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum475 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum475 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum475 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum475 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64892, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum476 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum476 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum476 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum476 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum476 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64893, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144449) =
      [(64891, 2), (64892, 2), (64893, 2)])

/-- Fully split scalar CSR row 144450, above 816169. -/
theorem row_144450 : ordinaryPi (FullData.A.row (144450 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 816169) := ⟨Elkies28.K28Z017.datum478.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144450 : Fin 149155) 816169
    Elkies28.K28Z017.datum478.translatedRoot Elkies28.K28Z017.datum479.translatedRoot Elkies28.K28Z017.datum480.translatedRoot
    Elkies28.K28Z017.datum478.exponent Elkies28.K28Z017.datum479.exponent Elkies28.K28Z017.datum480.exponent
    Elkies28.K28Z017.datum478.root Elkies28.K28Z017.datum479.root Elkies28.K28Z017.datum480.root
    64895 64896 64897
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum478 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum478 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum478 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum478 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum478 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64895, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum479 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum479 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum479 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum479 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum479 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64896, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum480 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum480 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum480 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum480 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum480 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64897, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144450) =
      [(64895, 2), (64896, 2), (64897, 2)])

/-- Fully split scalar CSR row 144451, above 816203. -/
theorem row_144451 : ordinaryPi (FullData.A.row (144451 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 816203) := ⟨Elkies28.K28Z017.datum482.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144451 : Fin 149155) 816203
    Elkies28.K28Z017.datum482.translatedRoot Elkies28.K28Z017.datum483.translatedRoot Elkies28.K28Z017.datum484.translatedRoot
    Elkies28.K28Z017.datum482.exponent Elkies28.K28Z017.datum483.exponent Elkies28.K28Z017.datum484.exponent
    Elkies28.K28Z017.datum482.root Elkies28.K28Z017.datum483.root Elkies28.K28Z017.datum484.root
    64899 64900 64901
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum482 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum482 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum482 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum482 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum482 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64899, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum483 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum483 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum483 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum483 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum483 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64900, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum484 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum484 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum484 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum484 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum484 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64901, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144451) =
      [(64899, 2), (64900, 2), (64901, 2)])

/-- Fully split scalar CSR row 144452, above 816209. -/
theorem row_144452 : ordinaryPi (FullData.A.row (144452 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 816209) := ⟨Elkies28.K28Z017.datum485.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144452 : Fin 149155) 816209
    Elkies28.K28Z017.datum485.translatedRoot Elkies28.K28Z017.datum486.translatedRoot Elkies28.K28Z017.datum487.translatedRoot
    Elkies28.K28Z017.datum485.exponent Elkies28.K28Z017.datum486.exponent Elkies28.K28Z017.datum487.exponent
    Elkies28.K28Z017.datum485.root Elkies28.K28Z017.datum486.root Elkies28.K28Z017.datum487.root
    64902 64903 64904
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum485 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum485 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum485 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum485 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum485 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64902, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum486 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum486 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum486 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum486 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum486 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64903, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum487 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum487 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum487 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum487 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum487 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64904, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144452) =
      [(64902, 2), (64903, 2), (64904, 2)])

/-- Fully split scalar CSR row 144453, above 816227. -/
theorem row_144453 : ordinaryPi (FullData.A.row (144453 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 816227) := ⟨Elkies28.K28Z017.datum488.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144453 : Fin 149155) 816227
    Elkies28.K28Z017.datum488.translatedRoot Elkies28.K28Z017.datum489.translatedRoot Elkies28.K28Z017.datum490.translatedRoot
    Elkies28.K28Z017.datum488.exponent Elkies28.K28Z017.datum489.exponent Elkies28.K28Z017.datum490.exponent
    Elkies28.K28Z017.datum488.root Elkies28.K28Z017.datum489.root Elkies28.K28Z017.datum490.root
    64905 64906 64907
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum488 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum488 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum488 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum488 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum488 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64905, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum489 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum489 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum489 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum489 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum489 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64906, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum490 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum490 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum490 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum490 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum490 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64907, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144453) =
      [(64905, 2), (64906, 2), (64907, 2)])

/-- Fully split scalar CSR row 144454, above 816317. -/
theorem row_144454 : ordinaryPi (FullData.A.row (144454 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 816317) := ⟨Elkies28.K28Z017.datum494.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144454 : Fin 149155) 816317
    Elkies28.K28Z017.datum494.translatedRoot Elkies28.K28Z017.datum495.translatedRoot Elkies28.K28Z017.datum496.translatedRoot
    Elkies28.K28Z017.datum494.exponent Elkies28.K28Z017.datum495.exponent Elkies28.K28Z017.datum496.exponent
    Elkies28.K28Z017.datum494.root Elkies28.K28Z017.datum495.root Elkies28.K28Z017.datum496.root
    64911 64912 64913
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum494 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum494 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum494 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum494 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum494 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64911, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum495 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum495 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum495 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum495 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum495 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64912, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum496 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum496 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum496 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum496 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum496 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64913, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144454) =
      [(64911, 2), (64912, 2), (64913, 2)])

/-- Fully split scalar CSR row 144455, above 816329. -/
theorem row_144455 : ordinaryPi (FullData.A.row (144455 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 816329) := ⟨Elkies28.K28Z017.datum497.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144455 : Fin 149155) 816329
    Elkies28.K28Z017.datum497.translatedRoot Elkies28.K28Z017.datum498.translatedRoot Elkies28.K28Z017.datum499.translatedRoot
    Elkies28.K28Z017.datum497.exponent Elkies28.K28Z017.datum498.exponent Elkies28.K28Z017.datum499.exponent
    Elkies28.K28Z017.datum497.root Elkies28.K28Z017.datum498.root Elkies28.K28Z017.datum499.root
    64914 64915 64916
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum497 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum497 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum497 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum497 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum497 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64914, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum498 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum498 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum498 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum498 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum498 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64915, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum499 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum499 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum499 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum499 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum499 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64916, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144455) =
      [(64914, 2), (64915, 2), (64916, 2)])

/-- Fully split scalar CSR row 144456, above 816341. -/
theorem row_144456 : ordinaryPi (FullData.A.row (144456 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 816341) := ⟨Elkies28.K28Z017.datum500.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144456 : Fin 149155) 816341
    Elkies28.K28Z017.datum500.translatedRoot Elkies28.K28Z017.datum501.translatedRoot Elkies28.K28Z017.datum502.translatedRoot
    Elkies28.K28Z017.datum500.exponent Elkies28.K28Z017.datum501.exponent Elkies28.K28Z017.datum502.exponent
    Elkies28.K28Z017.datum500.root Elkies28.K28Z017.datum501.root Elkies28.K28Z017.datum502.root
    64917 64918 64919
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum500 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum500 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum500 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum500 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum500 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64917, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum501 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum501 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum501 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum501 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum501 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64918, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum502 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum502 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum502 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum502 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum502 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64919, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144456) =
      [(64917, 2), (64918, 2), (64919, 2)])

/-- Fully split scalar CSR row 144457, above 816353. -/
theorem row_144457 : ordinaryPi (FullData.A.row (144457 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 816353) := ⟨Elkies28.K28Z017.datum503.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144457 : Fin 149155) 816353
    Elkies28.K28Z017.datum503.translatedRoot Elkies28.K28Z017.datum504.translatedRoot Elkies28.K28Z017.datum505.translatedRoot
    Elkies28.K28Z017.datum503.exponent Elkies28.K28Z017.datum504.exponent Elkies28.K28Z017.datum505.exponent
    Elkies28.K28Z017.datum503.root Elkies28.K28Z017.datum504.root Elkies28.K28Z017.datum505.root
    64920 64921 64922
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum503 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum503 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum503 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum503 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum503 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64920, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum504 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum504 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum504 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum504 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum504 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64921, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum505 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum505 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum505 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum505 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum505 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64922, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144457) =
      [(64920, 2), (64921, 2), (64922, 2)])

/-- Fully split scalar CSR row 144458, above 816377. -/
theorem row_144458 : ordinaryPi (FullData.A.row (144458 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 816377) := ⟨Elkies28.K28Z017.datum507.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144458 : Fin 149155) 816377
    Elkies28.K28Z017.datum507.translatedRoot Elkies28.K28Z017.datum508.translatedRoot Elkies28.K28Z017.datum509.translatedRoot
    Elkies28.K28Z017.datum507.exponent Elkies28.K28Z017.datum508.exponent Elkies28.K28Z017.datum509.exponent
    Elkies28.K28Z017.datum507.root Elkies28.K28Z017.datum508.root Elkies28.K28Z017.datum509.root
    64924 64925 64926
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum507 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum507 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum507 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum507 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum507 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64924, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum508 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum508 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum508 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum508 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum508 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64925, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum509 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum509 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum509 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum509 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum509 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64926, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144458) =
      [(64924, 2), (64925, 2), (64926, 2)])

/-- Fully split scalar CSR row 144459, above 816539. -/
theorem row_144459 : ordinaryPi (FullData.A.row (144459 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 816539) := ⟨Elkies28.K28Z017.datum514.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144459 : Fin 149155) 816539
    Elkies28.K28Z017.datum514.translatedRoot Elkies28.K28Z017.datum515.translatedRoot Elkies28.K28Z017.datum516.translatedRoot
    Elkies28.K28Z017.datum514.exponent Elkies28.K28Z017.datum515.exponent Elkies28.K28Z017.datum516.exponent
    Elkies28.K28Z017.datum514.root Elkies28.K28Z017.datum515.root Elkies28.K28Z017.datum516.root
    64931 64932 64933
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum514 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum514 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum514 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum514 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum514 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64931, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum515 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum515 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum515 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum515 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum515 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64932, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum516 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum516 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum516 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum516 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum516 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64933, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144459) =
      [(64931, 2), (64932, 2), (64933, 2)])

/-- Fully split scalar CSR row 144460, above 816547. -/
theorem row_144460 : ordinaryPi (FullData.A.row (144460 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 816547) := ⟨Elkies28.K28Z017.datum517.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144460 : Fin 149155) 816547
    Elkies28.K28Z017.datum517.translatedRoot Elkies28.K28Z017.datum518.translatedRoot Elkies28.K28Z017.datum519.translatedRoot
    Elkies28.K28Z017.datum517.exponent Elkies28.K28Z017.datum518.exponent Elkies28.K28Z017.datum519.exponent
    Elkies28.K28Z017.datum517.root Elkies28.K28Z017.datum518.root Elkies28.K28Z017.datum519.root
    64934 64935 64936
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum517 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum517 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum517 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum517 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum517 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum518 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum518 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum518 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum518 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum518 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64935, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum519 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum519 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum519 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum519 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum519 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64936, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144460) =
      [(64934, 2), (64935, 2), (64936, 2)])

/-- Fully split scalar CSR row 144461, above 816587. -/
theorem row_144461 : ordinaryPi (FullData.A.row (144461 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 816587) := ⟨Elkies28.K28Z017.datum521.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144461 : Fin 149155) 816587
    Elkies28.K28Z017.datum521.translatedRoot Elkies28.K28Z017.datum522.translatedRoot Elkies28.K28Z017.datum523.translatedRoot
    Elkies28.K28Z017.datum521.exponent Elkies28.K28Z017.datum522.exponent Elkies28.K28Z017.datum523.exponent
    Elkies28.K28Z017.datum521.root Elkies28.K28Z017.datum522.root Elkies28.K28Z017.datum523.root
    64938 64939 64940
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum521 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum521 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum521 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum521 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum521 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64938, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum522 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum522 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum522 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum522 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum522 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64939, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum523 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum523 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum523 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum523 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum523 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64940, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144461) =
      [(64938, 2), (64939, 2), (64940, 2)])

/-- Fully split scalar CSR row 144462, above 816691. -/
theorem row_144462 : ordinaryPi (FullData.A.row (144462 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 816691) := ⟨Elkies28.K28Z017.datum526.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144462 : Fin 149155) 816691
    Elkies28.K28Z017.datum526.translatedRoot Elkies28.K28Z017.datum527.translatedRoot Elkies28.K28Z017.datum528.translatedRoot
    Elkies28.K28Z017.datum526.exponent Elkies28.K28Z017.datum527.exponent Elkies28.K28Z017.datum528.exponent
    Elkies28.K28Z017.datum526.root Elkies28.K28Z017.datum527.root Elkies28.K28Z017.datum528.root
    64943 64944 64945
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum526 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum526 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum526 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum526 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum526 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64943, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum527 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum527 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum527 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum527 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum527 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64944, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum528 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum528 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum528 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum528 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum528 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64945, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144462) =
      [(64943, 2), (64944, 2), (64945, 2)])

/-- Fully split scalar CSR row 144463, above 816743. -/
theorem row_144463 : ordinaryPi (FullData.A.row (144463 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 816743) := ⟨Elkies28.K28Z017.datum529.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144463 : Fin 149155) 816743
    Elkies28.K28Z017.datum529.translatedRoot Elkies28.K28Z017.datum530.translatedRoot Elkies28.K28Z017.datum531.translatedRoot
    Elkies28.K28Z017.datum529.exponent Elkies28.K28Z017.datum530.exponent Elkies28.K28Z017.datum531.exponent
    Elkies28.K28Z017.datum529.root Elkies28.K28Z017.datum530.root Elkies28.K28Z017.datum531.root
    64946 64947 64948
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum529 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum529 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum529 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum529 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum529 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64946, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum530 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum530 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum530 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum530 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum530 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64947, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum531 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum531 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum531 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum531 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum531 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64948, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144463) =
      [(64946, 2), (64947, 2), (64948, 2)])

/-- Fully split scalar CSR row 144464, above 816769. -/
theorem row_144464 : ordinaryPi (FullData.A.row (144464 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 816769) := ⟨Elkies28.K28Z017.datum533.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144464 : Fin 149155) 816769
    Elkies28.K28Z017.datum533.translatedRoot Elkies28.K28Z017.datum534.translatedRoot Elkies28.K28Z017.datum535.translatedRoot
    Elkies28.K28Z017.datum533.exponent Elkies28.K28Z017.datum534.exponent Elkies28.K28Z017.datum535.exponent
    Elkies28.K28Z017.datum533.root Elkies28.K28Z017.datum534.root Elkies28.K28Z017.datum535.root
    64950 64951 64952
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum533 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum533 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum533 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum533 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum533 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64950, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum534 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum534 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum534 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum534 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum534 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64951, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum535 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum535 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum535 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum535 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum535 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64952, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144464) =
      [(64950, 2), (64951, 2), (64952, 2)])

/-- Fully split scalar CSR row 144465, above 817013. -/
theorem row_144465 : ordinaryPi (FullData.A.row (144465 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 817013) := ⟨Elkies28.K28Z017.datum550.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144465 : Fin 149155) 817013
    Elkies28.K28Z017.datum550.translatedRoot Elkies28.K28Z017.datum551.translatedRoot Elkies28.K28Z017.datum552.translatedRoot
    Elkies28.K28Z017.datum550.exponent Elkies28.K28Z017.datum551.exponent Elkies28.K28Z017.datum552.exponent
    Elkies28.K28Z017.datum550.root Elkies28.K28Z017.datum551.root Elkies28.K28Z017.datum552.root
    64967 64968 64969
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum550 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum550 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum550 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum550 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum550 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64967, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum551 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum551 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum551 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum551 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum551 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64968, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum552 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum552 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum552 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum552 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum552 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64969, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144465) =
      [(64967, 2), (64968, 2), (64969, 2)])

/-- Fully split scalar CSR row 144466, above 817051. -/
theorem row_144466 : ordinaryPi (FullData.A.row (144466 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 817051) := ⟨Elkies28.K28Z017.datum555.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144466 : Fin 149155) 817051
    Elkies28.K28Z017.datum555.translatedRoot Elkies28.K28Z017.datum556.translatedRoot Elkies28.K28Z017.datum557.translatedRoot
    Elkies28.K28Z017.datum555.exponent Elkies28.K28Z017.datum556.exponent Elkies28.K28Z017.datum557.exponent
    Elkies28.K28Z017.datum555.root Elkies28.K28Z017.datum556.root Elkies28.K28Z017.datum557.root
    64972 64973 64974
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum555 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum555 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum555 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum555 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum555 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64972, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum556 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum556 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum556 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum556 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum556 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64973, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum557 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum557 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum557 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum557 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum557 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64974, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144466) =
      [(64972, 2), (64973, 2), (64974, 2)])

/-- Fully split scalar CSR row 144467, above 817127. -/
theorem row_144467 : ordinaryPi (FullData.A.row (144467 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 817127) := ⟨Elkies28.K28Z017.datum563.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144467 : Fin 149155) 817127
    Elkies28.K28Z017.datum563.translatedRoot Elkies28.K28Z017.datum564.translatedRoot Elkies28.K28Z017.datum565.translatedRoot
    Elkies28.K28Z017.datum563.exponent Elkies28.K28Z017.datum564.exponent Elkies28.K28Z017.datum565.exponent
    Elkies28.K28Z017.datum563.root Elkies28.K28Z017.datum564.root Elkies28.K28Z017.datum565.root
    64980 64981 64982
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum563 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum563 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum563 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum563 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum563 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64980, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum564 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum564 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum564 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum564 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum564 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64981, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum565 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum565 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum565 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum565 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum565 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64982, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144467) =
      [(64980, 2), (64981, 2), (64982, 2)])

/-- Fully split scalar CSR row 144468, above 817151. -/
theorem row_144468 : ordinaryPi (FullData.A.row (144468 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 817151) := ⟨Elkies28.K28Z017.datum567.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144468 : Fin 149155) 817151
    Elkies28.K28Z017.datum567.translatedRoot Elkies28.K28Z017.datum568.translatedRoot Elkies28.K28Z017.datum569.translatedRoot
    Elkies28.K28Z017.datum567.exponent Elkies28.K28Z017.datum568.exponent Elkies28.K28Z017.datum569.exponent
    Elkies28.K28Z017.datum567.root Elkies28.K28Z017.datum568.root Elkies28.K28Z017.datum569.root
    64984 64985 64986
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum567 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum567 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum567 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum567 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum567 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64984, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum568 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum568 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum568 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum568 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum568 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64985, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum569 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum569 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum569 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum569 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum569 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64986, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144468) =
      [(64984, 2), (64985, 2), (64986, 2)])

/-- Fully split scalar CSR row 144469, above 817277. -/
theorem row_144469 : ordinaryPi (FullData.A.row (144469 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 817277) := ⟨Elkies28.K28Z017.datum575.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144469 : Fin 149155) 817277
    Elkies28.K28Z017.datum575.translatedRoot Elkies28.K28Z017.datum576.translatedRoot Elkies28.K28Z017.datum577.translatedRoot
    Elkies28.K28Z017.datum575.exponent Elkies28.K28Z017.datum576.exponent Elkies28.K28Z017.datum577.exponent
    Elkies28.K28Z017.datum575.root Elkies28.K28Z017.datum576.root Elkies28.K28Z017.datum577.root
    64992 64993 64994
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum575 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum575 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum575 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum575 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum575 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64992, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum576 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum576 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum576 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum576 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum576 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64993, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum577 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum577 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum577 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum577 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum577 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64994, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144469) =
      [(64992, 2), (64993, 2), (64994, 2)])

/-- Fully split scalar CSR row 144470, above 817409. -/
theorem row_144470 : ordinaryPi (FullData.A.row (144470 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 817409) := ⟨Elkies28.K28Z017.datum584.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144470 : Fin 149155) 817409
    Elkies28.K28Z017.datum584.translatedRoot Elkies28.K28Z017.datum585.translatedRoot Elkies28.K28Z017.datum586.translatedRoot
    Elkies28.K28Z017.datum584.exponent Elkies28.K28Z017.datum585.exponent Elkies28.K28Z017.datum586.exponent
    Elkies28.K28Z017.datum584.root Elkies28.K28Z017.datum585.root Elkies28.K28Z017.datum586.root
    65001 65002 65003
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum584 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum584 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum584 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum584 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum584 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65001, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum585 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum585 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum585 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum585 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum585 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65002, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum586 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum586 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum586 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum586 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum586 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65003, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144470) =
      [(65001, 2), (65002, 2), (65003, 2)])

/-- Fully split scalar CSR row 144471, above 817567. -/
theorem row_144471 : ordinaryPi (FullData.A.row (144471 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 817567) := ⟨Elkies28.K28Z017.datum592.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144471 : Fin 149155) 817567
    Elkies28.K28Z017.datum592.translatedRoot Elkies28.K28Z017.datum593.translatedRoot Elkies28.K28Z017.datum594.translatedRoot
    Elkies28.K28Z017.datum592.exponent Elkies28.K28Z017.datum593.exponent Elkies28.K28Z017.datum594.exponent
    Elkies28.K28Z017.datum592.root Elkies28.K28Z017.datum593.root Elkies28.K28Z017.datum594.root
    65009 65010 65011
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum592 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum592 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum592 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum592 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum592 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65009, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum593 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum593 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum593 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum593 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum593 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65010, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum594 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum594 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum594 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum594 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum594 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65011, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144471) =
      [(65009, 2), (65010, 2), (65011, 2)])

/-- Fully split scalar CSR row 144472, above 817709. -/
theorem row_144472 : ordinaryPi (FullData.A.row (144472 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 817709) := ⟨Elkies28.K28Z017.datum601.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144472 : Fin 149155) 817709
    Elkies28.K28Z017.datum601.translatedRoot Elkies28.K28Z017.datum602.translatedRoot Elkies28.K28Z017.datum603.translatedRoot
    Elkies28.K28Z017.datum601.exponent Elkies28.K28Z017.datum602.exponent Elkies28.K28Z017.datum603.exponent
    Elkies28.K28Z017.datum601.root Elkies28.K28Z017.datum602.root Elkies28.K28Z017.datum603.root
    65018 65019 65020
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum601 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum601 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum601 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum601 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum601 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65018, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum602 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum602 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum602 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum602 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum602 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65019, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum603 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum603 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum603 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum603 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum603 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65020, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144472) =
      [(65018, 2), (65019, 2), (65020, 2)])

/-- Fully split scalar CSR row 144473, above 817721. -/
theorem row_144473 : ordinaryPi (FullData.A.row (144473 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 817721) := ⟨Elkies28.K28Z017.datum605.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144473 : Fin 149155) 817721
    Elkies28.K28Z017.datum605.translatedRoot Elkies28.K28Z017.datum606.translatedRoot Elkies28.K28Z017.datum607.translatedRoot
    Elkies28.K28Z017.datum605.exponent Elkies28.K28Z017.datum606.exponent Elkies28.K28Z017.datum607.exponent
    Elkies28.K28Z017.datum605.root Elkies28.K28Z017.datum606.root Elkies28.K28Z017.datum607.root
    65022 65023 65024
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum605 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum605 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum605 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum605 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum605 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65022, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum606 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum606 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum606 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum606 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum606 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65023, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum607 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum607 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum607 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum607 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum607 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65024, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144473) =
      [(65022, 2), (65023, 2), (65024, 2)])

/-- Fully split scalar CSR row 144474, above 817723. -/
theorem row_144474 : ordinaryPi (FullData.A.row (144474 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 817723) := ⟨Elkies28.K28Z017.datum608.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144474 : Fin 149155) 817723
    Elkies28.K28Z017.datum608.translatedRoot Elkies28.K28Z017.datum609.translatedRoot Elkies28.K28Z017.datum610.translatedRoot
    Elkies28.K28Z017.datum608.exponent Elkies28.K28Z017.datum609.exponent Elkies28.K28Z017.datum610.exponent
    Elkies28.K28Z017.datum608.root Elkies28.K28Z017.datum609.root Elkies28.K28Z017.datum610.root
    65025 65026 65027
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum608 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum608 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum608 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum608 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum608 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65025, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum609 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum609 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum609 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum609 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum609 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65026, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum610 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum610 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum610 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum610 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum610 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65027, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144474) =
      [(65025, 2), (65026, 2), (65027, 2)])

/-- Fully split scalar CSR row 144475, above 817727. -/
theorem row_144475 : ordinaryPi (FullData.A.row (144475 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 817727) := ⟨Elkies28.K28Z017.datum611.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144475 : Fin 149155) 817727
    Elkies28.K28Z017.datum611.translatedRoot Elkies28.K28Z017.datum612.translatedRoot Elkies28.K28Z017.datum613.translatedRoot
    Elkies28.K28Z017.datum611.exponent Elkies28.K28Z017.datum612.exponent Elkies28.K28Z017.datum613.exponent
    Elkies28.K28Z017.datum611.root Elkies28.K28Z017.datum612.root Elkies28.K28Z017.datum613.root
    65028 65029 65030
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum611 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum611 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum611 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum611 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum611 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65028, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum612 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum612 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum612 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum612 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum612 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65029, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum613 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum613 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum613 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum613 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum613 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65030, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144475) =
      [(65028, 2), (65029, 2), (65030, 2)])

/-- Fully split scalar CSR row 144476, above 817787. -/
theorem row_144476 : ordinaryPi (FullData.A.row (144476 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 817787) := ⟨Elkies28.K28Z017.datum616.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144476 : Fin 149155) 817787
    Elkies28.K28Z017.datum616.translatedRoot Elkies28.K28Z017.datum617.translatedRoot Elkies28.K28Z017.datum618.translatedRoot
    Elkies28.K28Z017.datum616.exponent Elkies28.K28Z017.datum617.exponent Elkies28.K28Z017.datum618.exponent
    Elkies28.K28Z017.datum616.root Elkies28.K28Z017.datum617.root Elkies28.K28Z017.datum618.root
    65033 65034 65035
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum616 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum616 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum616 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum616 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum616 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum617 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum617 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum617 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum617 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum617 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65034, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum618 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum618 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum618 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum618 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum618 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65035, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144476) =
      [(65033, 2), (65034, 2), (65035, 2)])

/-- Fully split scalar CSR row 144477, above 817933. -/
theorem row_144477 : ordinaryPi (FullData.A.row (144477 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 817933) := ⟨Elkies28.K28Z017.datum626.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144477 : Fin 149155) 817933
    Elkies28.K28Z017.datum626.translatedRoot Elkies28.K28Z017.datum627.translatedRoot Elkies28.K28Z017.datum628.translatedRoot
    Elkies28.K28Z017.datum626.exponent Elkies28.K28Z017.datum627.exponent Elkies28.K28Z017.datum628.exponent
    Elkies28.K28Z017.datum626.root Elkies28.K28Z017.datum627.root Elkies28.K28Z017.datum628.root
    65043 65044 65045
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum626 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum626 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum626 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum626 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum626 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65043, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum627 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum627 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum627 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum627 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum627 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65044, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum628 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum628 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum628 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum628 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum628 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65045, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144477) =
      [(65043, 2), (65044, 2), (65045, 2)])

/-- Fully split scalar CSR row 144478, above 818219. -/
theorem row_144478 : ordinaryPi (FullData.A.row (144478 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 818219) := ⟨Elkies28.K28Z017.datum639.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144478 : Fin 149155) 818219
    Elkies28.K28Z017.datum639.translatedRoot Elkies28.K28Z017.datum640.translatedRoot Elkies28.K28Z017.datum641.translatedRoot
    Elkies28.K28Z017.datum639.exponent Elkies28.K28Z017.datum640.exponent Elkies28.K28Z017.datum641.exponent
    Elkies28.K28Z017.datum639.root Elkies28.K28Z017.datum640.root Elkies28.K28Z017.datum641.root
    65056 65057 65058
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum639 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum639 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum639 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum639 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum639 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65056, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum640 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum640 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum640 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum640 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum640 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65057, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum641 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum641 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum641 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum641 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum641 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65058, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144478) =
      [(65056, 2), (65057, 2), (65058, 2)])

/-- Fully split scalar CSR row 144479, above 818239. -/
theorem row_144479 : ordinaryPi (FullData.A.row (144479 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 818239) := ⟨Elkies28.K28Z017.datum642.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144479 : Fin 149155) 818239
    Elkies28.K28Z017.datum642.translatedRoot Elkies28.K28Z017.datum643.translatedRoot Elkies28.K28Z017.datum644.translatedRoot
    Elkies28.K28Z017.datum642.exponent Elkies28.K28Z017.datum643.exponent Elkies28.K28Z017.datum644.exponent
    Elkies28.K28Z017.datum642.root Elkies28.K28Z017.datum643.root Elkies28.K28Z017.datum644.root
    65059 65060 65061
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum642 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum642 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum642 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum642 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum642 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65059, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum643 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum643 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum643 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum643 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum643 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65060, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum644 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum644 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum644 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum644 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum644 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65061, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144479) =
      [(65059, 2), (65060, 2), (65061, 2)])

/-- Fully split scalar CSR row 144480, above 818309. -/
theorem row_144480 : ordinaryPi (FullData.A.row (144480 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 818309) := ⟨Elkies28.K28Z017.datum649.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144480 : Fin 149155) 818309
    Elkies28.K28Z017.datum649.translatedRoot Elkies28.K28Z017.datum650.translatedRoot Elkies28.K28Z017.datum651.translatedRoot
    Elkies28.K28Z017.datum649.exponent Elkies28.K28Z017.datum650.exponent Elkies28.K28Z017.datum651.exponent
    Elkies28.K28Z017.datum649.root Elkies28.K28Z017.datum650.root Elkies28.K28Z017.datum651.root
    65066 65067 65068
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum649 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum649 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum649 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum649 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum649 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65066, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum650 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum650 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum650 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum650 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum650 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65067, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum651 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum651 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum651 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum651 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum651 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65068, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144480) =
      [(65066, 2), (65067, 2), (65068, 2)])

/-- Fully split scalar CSR row 144481, above 818339. -/
theorem row_144481 : ordinaryPi (FullData.A.row (144481 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 818339) := ⟨Elkies28.K28Z017.datum652.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144481 : Fin 149155) 818339
    Elkies28.K28Z017.datum652.translatedRoot Elkies28.K28Z017.datum653.translatedRoot Elkies28.K28Z017.datum654.translatedRoot
    Elkies28.K28Z017.datum652.exponent Elkies28.K28Z017.datum653.exponent Elkies28.K28Z017.datum654.exponent
    Elkies28.K28Z017.datum652.root Elkies28.K28Z017.datum653.root Elkies28.K28Z017.datum654.root
    65069 65070 65071
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum652 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum652 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum652 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum652 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum652 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65069, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum653 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum653 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum653 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum653 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum653 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum654 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum654 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum654 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum654 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum654 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65071, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144481) =
      [(65069, 2), (65070, 2), (65071, 2)])

/-- Fully split scalar CSR row 144482, above 818353. -/
theorem row_144482 : ordinaryPi (FullData.A.row (144482 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 818353) := ⟨Elkies28.K28Z017.datum656.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144482 : Fin 149155) 818353
    Elkies28.K28Z017.datum656.translatedRoot Elkies28.K28Z017.datum657.translatedRoot Elkies28.K28Z017.datum658.translatedRoot
    Elkies28.K28Z017.datum656.exponent Elkies28.K28Z017.datum657.exponent Elkies28.K28Z017.datum658.exponent
    Elkies28.K28Z017.datum656.root Elkies28.K28Z017.datum657.root Elkies28.K28Z017.datum658.root
    65073 65074 65075
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum656 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum656 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum656 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum656 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum656 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65073, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum657 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum657 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum657 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum657 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum657 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65074, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum658 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum658 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum658 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum658 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum658 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65075, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144482) =
      [(65073, 2), (65074, 2), (65075, 2)])

/-- Fully split scalar CSR row 144483, above 818359. -/
theorem row_144483 : ordinaryPi (FullData.A.row (144483 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 818359) := ⟨Elkies28.K28Z017.datum659.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144483 : Fin 149155) 818359
    Elkies28.K28Z017.datum659.translatedRoot Elkies28.K28Z017.datum660.translatedRoot Elkies28.K28Z017.datum661.translatedRoot
    Elkies28.K28Z017.datum659.exponent Elkies28.K28Z017.datum660.exponent Elkies28.K28Z017.datum661.exponent
    Elkies28.K28Z017.datum659.root Elkies28.K28Z017.datum660.root Elkies28.K28Z017.datum661.root
    65076 65077 65078
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum659 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum659 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum659 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum659 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum659 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65076, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum660 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum660 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum660 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum660 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum660 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65077, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum661 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum661 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum661 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum661 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum661 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65078, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144483) =
      [(65076, 2), (65077, 2), (65078, 2)])

/-- Fully split scalar CSR row 144484, above 818393. -/
theorem row_144484 : ordinaryPi (FullData.A.row (144484 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 818393) := ⟨Elkies28.K28Z017.datum664.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144484 : Fin 149155) 818393
    Elkies28.K28Z017.datum664.translatedRoot Elkies28.K28Z017.datum665.translatedRoot Elkies28.K28Z017.datum666.translatedRoot
    Elkies28.K28Z017.datum664.exponent Elkies28.K28Z017.datum665.exponent Elkies28.K28Z017.datum666.exponent
    Elkies28.K28Z017.datum664.root Elkies28.K28Z017.datum665.root Elkies28.K28Z017.datum666.root
    65081 65082 65083
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum664 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum664 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum664 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum664 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum664 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65081, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum665 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum665 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum665 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum665 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum665 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65082, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum666 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum666 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum666 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum666 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum666 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65083, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144484) =
      [(65081, 2), (65082, 2), (65083, 2)])

/-- Fully split scalar CSR row 144485, above 818509. -/
theorem row_144485 : ordinaryPi (FullData.A.row (144485 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 818509) := ⟨Elkies28.K28Z017.datum668.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144485 : Fin 149155) 818509
    Elkies28.K28Z017.datum668.translatedRoot Elkies28.K28Z017.datum669.translatedRoot Elkies28.K28Z017.datum670.translatedRoot
    Elkies28.K28Z017.datum668.exponent Elkies28.K28Z017.datum669.exponent Elkies28.K28Z017.datum670.exponent
    Elkies28.K28Z017.datum668.root Elkies28.K28Z017.datum669.root Elkies28.K28Z017.datum670.root
    65085 65086 65087
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum668 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum668 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum668 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum668 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum668 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65085, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum669 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum669 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum669 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum669 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum669 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum670 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum670 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum670 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum670 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum670 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65087, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144485) =
      [(65085, 2), (65086, 2), (65087, 2)])

/-- Fully split scalar CSR row 144486, above 818683. -/
theorem row_144486 : ordinaryPi (FullData.A.row (144486 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 818683) := ⟨Elkies28.K28Z017.datum676.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144486 : Fin 149155) 818683
    Elkies28.K28Z017.datum676.translatedRoot Elkies28.K28Z017.datum677.translatedRoot Elkies28.K28Z017.datum678.translatedRoot
    Elkies28.K28Z017.datum676.exponent Elkies28.K28Z017.datum677.exponent Elkies28.K28Z017.datum678.exponent
    Elkies28.K28Z017.datum676.root Elkies28.K28Z017.datum677.root Elkies28.K28Z017.datum678.root
    65093 65094 65095
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum676 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum676 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum676 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum676 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum676 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65093, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum677 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum677 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum677 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum677 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum677 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65094, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum678 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum678 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum678 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum678 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum678 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65095, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144486) =
      [(65093, 2), (65094, 2), (65095, 2)])

/-- Fully split scalar CSR row 144487, above 818689. -/
theorem row_144487 : ordinaryPi (FullData.A.row (144487 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 818689) := ⟨Elkies28.K28Z017.datum680.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144487 : Fin 149155) 818689
    Elkies28.K28Z017.datum680.translatedRoot Elkies28.K28Z017.datum681.translatedRoot Elkies28.K28Z017.datum682.translatedRoot
    Elkies28.K28Z017.datum680.exponent Elkies28.K28Z017.datum681.exponent Elkies28.K28Z017.datum682.exponent
    Elkies28.K28Z017.datum680.root Elkies28.K28Z017.datum681.root Elkies28.K28Z017.datum682.root
    65097 65098 65099
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum680 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum680 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum680 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum680 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum680 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65097, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum681 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum681 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum681 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum681 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum681 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65098, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum682 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum682 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum682 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum682 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum682 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65099, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144487) =
      [(65097, 2), (65098, 2), (65099, 2)])

/-- Fully split scalar CSR row 144488, above 818821. -/
theorem row_144488 : ordinaryPi (FullData.A.row (144488 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 818821) := ⟨Elkies28.K28Z017.datum687.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144488 : Fin 149155) 818821
    Elkies28.K28Z017.datum687.translatedRoot Elkies28.K28Z017.datum688.translatedRoot Elkies28.K28Z017.datum689.translatedRoot
    Elkies28.K28Z017.datum687.exponent Elkies28.K28Z017.datum688.exponent Elkies28.K28Z017.datum689.exponent
    Elkies28.K28Z017.datum687.root Elkies28.K28Z017.datum688.root Elkies28.K28Z017.datum689.root
    65104 65105 65106
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum687 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum687 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum687 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum687 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum687 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65104, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum688 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum688 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum688 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum688 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum688 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65105, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum689 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum689 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum689 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum689 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum689 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65106, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144488) =
      [(65104, 2), (65105, 2), (65106, 2)])

/-- Fully split scalar CSR row 144489, above 818969. -/
theorem row_144489 : ordinaryPi (FullData.A.row (144489 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 818969) := ⟨Elkies28.K28Z017.datum693.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144489 : Fin 149155) 818969
    Elkies28.K28Z017.datum693.translatedRoot Elkies28.K28Z017.datum694.translatedRoot Elkies28.K28Z017.datum695.translatedRoot
    Elkies28.K28Z017.datum693.exponent Elkies28.K28Z017.datum694.exponent Elkies28.K28Z017.datum695.exponent
    Elkies28.K28Z017.datum693.root Elkies28.K28Z017.datum694.root Elkies28.K28Z017.datum695.root
    65110 65111 65112
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum693 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum693 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum693 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum693 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum693 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum694 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum694 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum694 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum694 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum694 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65111, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum695 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum695 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum695 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum695 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum695 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65112, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144489) =
      [(65110, 2), (65111, 2), (65112, 2)])

/-- Fully split scalar CSR row 144490, above 819001. -/
theorem row_144490 : ordinaryPi (FullData.A.row (144490 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 819001) := ⟨Elkies28.K28Z017.datum696.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144490 : Fin 149155) 819001
    Elkies28.K28Z017.datum696.translatedRoot Elkies28.K28Z017.datum697.translatedRoot Elkies28.K28Z017.datum698.translatedRoot
    Elkies28.K28Z017.datum696.exponent Elkies28.K28Z017.datum697.exponent Elkies28.K28Z017.datum698.exponent
    Elkies28.K28Z017.datum696.root Elkies28.K28Z017.datum697.root Elkies28.K28Z017.datum698.root
    65113 65114 65115
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum696 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum696 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum696 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum696 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum696 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65113, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum697 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum697 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum697 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum697 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum697 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65114, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum698 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum698 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum698 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum698 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum698 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65115, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144490) =
      [(65113, 2), (65114, 2), (65115, 2)])

/-- Fully split scalar CSR row 144491, above 819037. -/
theorem row_144491 : ordinaryPi (FullData.A.row (144491 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 819037) := ⟨Elkies28.K28Z017.datum702.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144491 : Fin 149155) 819037
    Elkies28.K28Z017.datum702.translatedRoot Elkies28.K28Z017.datum703.translatedRoot Elkies28.K28Z017.datum704.translatedRoot
    Elkies28.K28Z017.datum702.exponent Elkies28.K28Z017.datum703.exponent Elkies28.K28Z017.datum704.exponent
    Elkies28.K28Z017.datum702.root Elkies28.K28Z017.datum703.root Elkies28.K28Z017.datum704.root
    65119 65120 65121
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum702 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum702 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum702 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum702 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum702 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65119, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum703 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum703 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum703 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum703 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum703 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65120, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum704 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum704 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum704 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum704 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum704 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65121, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144491) =
      [(65119, 2), (65120, 2), (65121, 2)])

/-- Fully split scalar CSR row 144492, above 819101. -/
theorem row_144492 : ordinaryPi (FullData.A.row (144492 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 819101) := ⟨Elkies28.K28Z017.datum707.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144492 : Fin 149155) 819101
    Elkies28.K28Z017.datum707.translatedRoot Elkies28.K28Z017.datum708.translatedRoot Elkies28.K28Z017.datum709.translatedRoot
    Elkies28.K28Z017.datum707.exponent Elkies28.K28Z017.datum708.exponent Elkies28.K28Z017.datum709.exponent
    Elkies28.K28Z017.datum707.root Elkies28.K28Z017.datum708.root Elkies28.K28Z017.datum709.root
    65124 65125 65126
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum707 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum707 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum707 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum707 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum707 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65124, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum708 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum708 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum708 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum708 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum708 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65125, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum709 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum709 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum709 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum709 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum709 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65126, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144492) =
      [(65124, 2), (65125, 2), (65126, 2)])

/-- Fully split scalar CSR row 144493, above 819131. -/
theorem row_144493 : ordinaryPi (FullData.A.row (144493 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 819131) := ⟨Elkies28.K28Z017.datum710.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144493 : Fin 149155) 819131
    Elkies28.K28Z017.datum710.translatedRoot Elkies28.K28Z017.datum711.translatedRoot Elkies28.K28Z017.datum712.translatedRoot
    Elkies28.K28Z017.datum710.exponent Elkies28.K28Z017.datum711.exponent Elkies28.K28Z017.datum712.exponent
    Elkies28.K28Z017.datum710.root Elkies28.K28Z017.datum711.root Elkies28.K28Z017.datum712.root
    65127 65128 65129
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum710 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum710 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum710 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum710 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum710 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65127, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum711 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum711 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum711 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum711 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum711 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65128, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum712 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum712 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum712 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum712 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum712 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65129, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144493) =
      [(65127, 2), (65128, 2), (65129, 2)])

/-- Fully split scalar CSR row 144494, above 819149. -/
theorem row_144494 : ordinaryPi (FullData.A.row (144494 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 819149) := ⟨Elkies28.K28Z017.datum713.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144494 : Fin 149155) 819149
    Elkies28.K28Z017.datum713.translatedRoot Elkies28.K28Z017.datum714.translatedRoot Elkies28.K28Z017.datum715.translatedRoot
    Elkies28.K28Z017.datum713.exponent Elkies28.K28Z017.datum714.exponent Elkies28.K28Z017.datum715.exponent
    Elkies28.K28Z017.datum713.root Elkies28.K28Z017.datum714.root Elkies28.K28Z017.datum715.root
    65130 65131 65132
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum713 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum713 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum713 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum713 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum713 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65130, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum714 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum714 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum714 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum714 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum714 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65131, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum715 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum715 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum715 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum715 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum715 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65132, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144494) =
      [(65130, 2), (65131, 2), (65132, 2)])

/-- Fully split scalar CSR row 144495, above 819173. -/
theorem row_144495 : ordinaryPi (FullData.A.row (144495 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 819173) := ⟨Elkies28.K28Z017.datum718.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144495 : Fin 149155) 819173
    Elkies28.K28Z017.datum718.translatedRoot Elkies28.K28Z017.datum719.translatedRoot Elkies28.K28Z017.datum720.translatedRoot
    Elkies28.K28Z017.datum718.exponent Elkies28.K28Z017.datum719.exponent Elkies28.K28Z017.datum720.exponent
    Elkies28.K28Z017.datum718.root Elkies28.K28Z017.datum719.root Elkies28.K28Z017.datum720.root
    65135 65136 65137
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum718 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum718 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum718 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum718 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum718 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65135, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum719 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum719 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum719 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum719 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum719 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65136, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum720 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum720 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum720 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum720 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum720 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65137, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144495) =
      [(65135, 2), (65136, 2), (65137, 2)])

/-- Fully split scalar CSR row 144496, above 819263. -/
theorem row_144496 : ordinaryPi (FullData.A.row (144496 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 819263) := ⟨Elkies28.K28Z017.datum727.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144496 : Fin 149155) 819263
    Elkies28.K28Z017.datum727.translatedRoot Elkies28.K28Z017.datum728.translatedRoot Elkies28.K28Z017.datum729.translatedRoot
    Elkies28.K28Z017.datum727.exponent Elkies28.K28Z017.datum728.exponent Elkies28.K28Z017.datum729.exponent
    Elkies28.K28Z017.datum727.root Elkies28.K28Z017.datum728.root Elkies28.K28Z017.datum729.root
    65144 65145 65146
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum727 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum727 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum727 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum727 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum727 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65144, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum728 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum728 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum728 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum728 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum728 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65145, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum729 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum729 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum729 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum729 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum729 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65146, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144496) =
      [(65144, 2), (65145, 2), (65146, 2)])

/-- Fully split scalar CSR row 144497, above 819271. -/
theorem row_144497 : ordinaryPi (FullData.A.row (144497 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 819271) := ⟨Elkies28.K28Z017.datum730.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144497 : Fin 149155) 819271
    Elkies28.K28Z017.datum730.translatedRoot Elkies28.K28Z017.datum731.translatedRoot Elkies28.K28Z017.datum732.translatedRoot
    Elkies28.K28Z017.datum730.exponent Elkies28.K28Z017.datum731.exponent Elkies28.K28Z017.datum732.exponent
    Elkies28.K28Z017.datum730.root Elkies28.K28Z017.datum731.root Elkies28.K28Z017.datum732.root
    65147 65148 65149
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum730 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum730 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum730 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum730 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum730 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65147, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum731 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum731 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum731 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum731 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum731 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65148, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum732 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum732 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum732 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum732 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum732 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65149, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144497) =
      [(65147, 2), (65148, 2), (65149, 2)])

/-- Fully split scalar CSR row 144498, above 819289. -/
theorem row_144498 : ordinaryPi (FullData.A.row (144498 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 819289) := ⟨Elkies28.K28Z017.datum733.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144498 : Fin 149155) 819289
    Elkies28.K28Z017.datum733.translatedRoot Elkies28.K28Z017.datum734.translatedRoot Elkies28.K28Z017.datum735.translatedRoot
    Elkies28.K28Z017.datum733.exponent Elkies28.K28Z017.datum734.exponent Elkies28.K28Z017.datum735.exponent
    Elkies28.K28Z017.datum733.root Elkies28.K28Z017.datum734.root Elkies28.K28Z017.datum735.root
    65150 65151 65152
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum733 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum733 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum733 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum733 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum733 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65150, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum734 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum734 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum734 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum734 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum734 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65151, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum735 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum735 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum735 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum735 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum735 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65152, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144498) =
      [(65150, 2), (65151, 2), (65152, 2)])

/-- Fully split scalar CSR row 144499, above 819389. -/
theorem row_144499 : ordinaryPi (FullData.A.row (144499 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 819389) := ⟨Elkies28.K28Z017.datum740.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144499 : Fin 149155) 819389
    Elkies28.K28Z017.datum740.translatedRoot Elkies28.K28Z017.datum741.translatedRoot Elkies28.K28Z017.datum742.translatedRoot
    Elkies28.K28Z017.datum740.exponent Elkies28.K28Z017.datum741.exponent Elkies28.K28Z017.datum742.exponent
    Elkies28.K28Z017.datum740.root Elkies28.K28Z017.datum741.root Elkies28.K28Z017.datum742.root
    65157 65158 65159
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum740 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum740 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum740 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum740 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum740 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65157, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum741 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum741 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum741 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum741 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum741 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65158, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum742 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum742 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum742 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum742 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum742 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65159, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144499) =
      [(65157, 2), (65158, 2), (65159, 2)])

/-- Fully split scalar CSR row 144500, above 819409. -/
theorem row_144500 : ordinaryPi (FullData.A.row (144500 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 819409) := ⟨Elkies28.K28Z017.datum743.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144500 : Fin 149155) 819409
    Elkies28.K28Z017.datum743.translatedRoot Elkies28.K28Z017.datum744.translatedRoot Elkies28.K28Z017.datum745.translatedRoot
    Elkies28.K28Z017.datum743.exponent Elkies28.K28Z017.datum744.exponent Elkies28.K28Z017.datum745.exponent
    Elkies28.K28Z017.datum743.root Elkies28.K28Z017.datum744.root Elkies28.K28Z017.datum745.root
    65160 65161 65162
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum743 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum743 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum743 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum743 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum743 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65160, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum744 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum744 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum744 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum744 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum744 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum745 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum745 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum745 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum745 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum745 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65162, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144500) =
      [(65160, 2), (65161, 2), (65162, 2)])

/-- Fully split scalar CSR row 144501, above 819419. -/
theorem row_144501 : ordinaryPi (FullData.A.row (144501 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 819419) := ⟨Elkies28.K28Z017.datum746.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144501 : Fin 149155) 819419
    Elkies28.K28Z017.datum746.translatedRoot Elkies28.K28Z017.datum747.translatedRoot Elkies28.K28Z017.datum748.translatedRoot
    Elkies28.K28Z017.datum746.exponent Elkies28.K28Z017.datum747.exponent Elkies28.K28Z017.datum748.exponent
    Elkies28.K28Z017.datum746.root Elkies28.K28Z017.datum747.root Elkies28.K28Z017.datum748.root
    65163 65164 65165
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum746 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum746 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum746 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum746 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum746 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65163, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum747 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum747 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum747 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum747 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum747 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65164, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum748 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum748 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum748 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum748 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum748 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65165, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144501) =
      [(65163, 2), (65164, 2), (65165, 2)])

/-- Fully split scalar CSR row 144502, above 819443. -/
theorem row_144502 : ordinaryPi (FullData.A.row (144502 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 819443) := ⟨Elkies28.K28Z017.datum750.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144502 : Fin 149155) 819443
    Elkies28.K28Z017.datum750.translatedRoot Elkies28.K28Z017.datum751.translatedRoot Elkies28.K28Z017.datum752.translatedRoot
    Elkies28.K28Z017.datum750.exponent Elkies28.K28Z017.datum751.exponent Elkies28.K28Z017.datum752.exponent
    Elkies28.K28Z017.datum750.root Elkies28.K28Z017.datum751.root Elkies28.K28Z017.datum752.root
    65167 65168 65169
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum750 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum750 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum750 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum750 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum750 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65167, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum751 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum751 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum751 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum751 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum751 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65168, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum752 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum752 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum752 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum752 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum752 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65169, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144502) =
      [(65167, 2), (65168, 2), (65169, 2)])

/-- Fully split scalar CSR row 144503, above 819487. -/
theorem row_144503 : ordinaryPi (FullData.A.row (144503 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 819487) := ⟨Elkies28.K28Z017.datum756.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144503 : Fin 149155) 819487
    Elkies28.K28Z017.datum756.translatedRoot Elkies28.K28Z017.datum757.translatedRoot Elkies28.K28Z017.datum758.translatedRoot
    Elkies28.K28Z017.datum756.exponent Elkies28.K28Z017.datum757.exponent Elkies28.K28Z017.datum758.exponent
    Elkies28.K28Z017.datum756.root Elkies28.K28Z017.datum757.root Elkies28.K28Z017.datum758.root
    65173 65174 65175
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum756 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum756 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum756 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum756 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum756 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65173, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum757 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum757 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum757 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum757 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum757 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65174, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum758 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum758 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum758 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum758 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum758 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65175, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144503) =
      [(65173, 2), (65174, 2), (65175, 2)])

/-- Fully split scalar CSR row 144504, above 819491. -/
theorem row_144504 : ordinaryPi (FullData.A.row (144504 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 819491) := ⟨Elkies28.K28Z017.datum759.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144504 : Fin 149155) 819491
    Elkies28.K28Z017.datum759.translatedRoot Elkies28.K28Z017.datum760.translatedRoot Elkies28.K28Z017.datum761.translatedRoot
    Elkies28.K28Z017.datum759.exponent Elkies28.K28Z017.datum760.exponent Elkies28.K28Z017.datum761.exponent
    Elkies28.K28Z017.datum759.root Elkies28.K28Z017.datum760.root Elkies28.K28Z017.datum761.root
    65176 65177 65178
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum759 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum759 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum759 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum759 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum759 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65176, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum760 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum760 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum760 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum760 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum760 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65177, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum761 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum761 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum761 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum761 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum761 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65178, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144504) =
      [(65176, 2), (65177, 2), (65178, 2)])

/-- Fully split scalar CSR row 144505, above 819493. -/
theorem row_144505 : ordinaryPi (FullData.A.row (144505 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 819493) := ⟨Elkies28.K28Z017.datum762.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144505 : Fin 149155) 819493
    Elkies28.K28Z017.datum762.translatedRoot Elkies28.K28Z017.datum763.translatedRoot Elkies28.K28Z017.datum764.translatedRoot
    Elkies28.K28Z017.datum762.exponent Elkies28.K28Z017.datum763.exponent Elkies28.K28Z017.datum764.exponent
    Elkies28.K28Z017.datum762.root Elkies28.K28Z017.datum763.root Elkies28.K28Z017.datum764.root
    65179 65180 65181
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum762 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum762 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum762 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum762 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum762 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65179, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum763 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum763 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum763 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum763 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum763 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65180, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum764 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum764 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum764 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum764 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum764 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65181, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144505) =
      [(65179, 2), (65180, 2), (65181, 2)])

/-- Fully split scalar CSR row 144506, above 819593. -/
theorem row_144506 : ordinaryPi (FullData.A.row (144506 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 819593) := ⟨Elkies28.K28Z017.datum769.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144506 : Fin 149155) 819593
    Elkies28.K28Z017.datum769.translatedRoot Elkies28.K28Z017.datum770.translatedRoot Elkies28.K28Z017.datum771.translatedRoot
    Elkies28.K28Z017.datum769.exponent Elkies28.K28Z017.datum770.exponent Elkies28.K28Z017.datum771.exponent
    Elkies28.K28Z017.datum769.root Elkies28.K28Z017.datum770.root Elkies28.K28Z017.datum771.root
    65186 65187 65188
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum769 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum769 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum769 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum769 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum769 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65186, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum770 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum770 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum770 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum770 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum770 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65187, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum771 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum771 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum771 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum771 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum771 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65188, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144506) =
      [(65186, 2), (65187, 2), (65188, 2)])

/-- Fully split scalar CSR row 144507, above 819617. -/
theorem row_144507 : ordinaryPi (FullData.A.row (144507 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 819617) := ⟨Elkies28.K28Z017.datum773.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144507 : Fin 149155) 819617
    Elkies28.K28Z017.datum773.translatedRoot Elkies28.K28Z017.datum774.translatedRoot Elkies28.K28Z017.datum775.translatedRoot
    Elkies28.K28Z017.datum773.exponent Elkies28.K28Z017.datum774.exponent Elkies28.K28Z017.datum775.exponent
    Elkies28.K28Z017.datum773.root Elkies28.K28Z017.datum774.root Elkies28.K28Z017.datum775.root
    65190 65191 65192
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum773 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum773 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum773 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum773 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum773 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65190, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum774 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum774 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum774 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum774 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum774 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65191, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum775 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum775 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum775 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum775 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum775 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65192, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144507) =
      [(65190, 2), (65191, 2), (65192, 2)])

/-- Fully split scalar CSR row 144508, above 819691. -/
theorem row_144508 : ordinaryPi (FullData.A.row (144508 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 819691) := ⟨Elkies28.K28Z017.datum779.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144508 : Fin 149155) 819691
    Elkies28.K28Z017.datum779.translatedRoot Elkies28.K28Z017.datum780.translatedRoot Elkies28.K28Z017.datum781.translatedRoot
    Elkies28.K28Z017.datum779.exponent Elkies28.K28Z017.datum780.exponent Elkies28.K28Z017.datum781.exponent
    Elkies28.K28Z017.datum779.root Elkies28.K28Z017.datum780.root Elkies28.K28Z017.datum781.root
    65196 65197 65198
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum779 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum779 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum779 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum779 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum779 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum780 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum780 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum780 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum780 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum780 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65197, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum781 ∈ Elkies28.K28C325.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum781 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum781 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum781 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum781 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65198, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144508) =
      [(65196, 2), (65197, 2), (65198, 2)])

/-- Fully split scalar CSR row 144509, above 819827. -/
theorem row_144509 : ordinaryPi (FullData.A.row (144509 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 819827) := ⟨Elkies28.K28Z017.datum790.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144509 : Fin 149155) 819827
    Elkies28.K28Z017.datum790.translatedRoot Elkies28.K28Z017.datum791.translatedRoot Elkies28.K28Z017.datum792.translatedRoot
    Elkies28.K28Z017.datum790.exponent Elkies28.K28Z017.datum791.exponent Elkies28.K28Z017.datum792.exponent
    Elkies28.K28Z017.datum790.root Elkies28.K28Z017.datum791.root Elkies28.K28Z017.datum792.root
    65207 65208 65209
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum790 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum790 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum790 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum790 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum790 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65207, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum791 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum791 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum791 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum791 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum791 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65208, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum792 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum792 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum792 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum792 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum792 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65209, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144509) =
      [(65207, 2), (65208, 2), (65209, 2)])

/-- Fully split scalar CSR row 144510, above 819913. -/
theorem row_144510 : ordinaryPi (FullData.A.row (144510 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 819913) := ⟨Elkies28.K28Z017.datum796.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144510 : Fin 149155) 819913
    Elkies28.K28Z017.datum796.translatedRoot Elkies28.K28Z017.datum797.translatedRoot Elkies28.K28Z017.datum798.translatedRoot
    Elkies28.K28Z017.datum796.exponent Elkies28.K28Z017.datum797.exponent Elkies28.K28Z017.datum798.exponent
    Elkies28.K28Z017.datum796.root Elkies28.K28Z017.datum797.root Elkies28.K28Z017.datum798.root
    65213 65214 65215
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum796 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum796 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum796 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum796 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum796 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65213, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum797 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum797 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum797 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum797 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum797 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum798 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum798 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum798 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum798 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum798 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65215, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144510) =
      [(65213, 2), (65214, 2), (65215, 2)])

/-- Fully split scalar CSR row 144511, above 819937. -/
theorem row_144511 : ordinaryPi (FullData.A.row (144511 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 819937) := ⟨Elkies28.K28Z017.datum799.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144511 : Fin 149155) 819937
    Elkies28.K28Z017.datum799.translatedRoot Elkies28.K28Z017.datum800.translatedRoot Elkies28.K28Z017.datum801.translatedRoot
    Elkies28.K28Z017.datum799.exponent Elkies28.K28Z017.datum800.exponent Elkies28.K28Z017.datum801.exponent
    Elkies28.K28Z017.datum799.root Elkies28.K28Z017.datum800.root Elkies28.K28Z017.datum801.root
    65216 65217 65218
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum799 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum799 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum799 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum799 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum799 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65216, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum800 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum800 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum800 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum800 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum800 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum801 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum801 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum801 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum801 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum801 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65218, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144511) =
      [(65216, 2), (65217, 2), (65218, 2)])

/-- Fully split scalar CSR row 144512, above 820037. -/
theorem row_144512 : ordinaryPi (FullData.A.row (144512 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 820037) := ⟨Elkies28.K28Z017.datum803.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144512 : Fin 149155) 820037
    Elkies28.K28Z017.datum803.translatedRoot Elkies28.K28Z017.datum804.translatedRoot Elkies28.K28Z017.datum805.translatedRoot
    Elkies28.K28Z017.datum803.exponent Elkies28.K28Z017.datum804.exponent Elkies28.K28Z017.datum805.exponent
    Elkies28.K28Z017.datum803.root Elkies28.K28Z017.datum804.root Elkies28.K28Z017.datum805.root
    65220 65221 65222
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum803 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum803 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum803 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum803 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum803 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65220, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum804 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum804 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum804 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum804 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum804 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum805 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum805 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum805 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum805 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum805 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65222, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144512) =
      [(65220, 2), (65221, 2), (65222, 2)])

/-- Fully split scalar CSR row 144513, above 820273. -/
theorem row_144513 : ordinaryPi (FullData.A.row (144513 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 820273) := ⟨Elkies28.K28Z017.datum817.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144513 : Fin 149155) 820273
    Elkies28.K28Z017.datum817.translatedRoot Elkies28.K28Z017.datum818.translatedRoot Elkies28.K28Z017.datum819.translatedRoot
    Elkies28.K28Z017.datum817.exponent Elkies28.K28Z017.datum818.exponent Elkies28.K28Z017.datum819.exponent
    Elkies28.K28Z017.datum817.root Elkies28.K28Z017.datum818.root Elkies28.K28Z017.datum819.root
    65234 65235 65236
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum817 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum817 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum817 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum817 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum817 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65234, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum818 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum818 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum818 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum818 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum818 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65235, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum819 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum819 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum819 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum819 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum819 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65236, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144513) =
      [(65234, 2), (65235, 2), (65236, 2)])

/-- Fully split scalar CSR row 144514, above 820333. -/
theorem row_144514 : ordinaryPi (FullData.A.row (144514 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 820333) := ⟨Elkies28.K28Z017.datum823.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144514 : Fin 149155) 820333
    Elkies28.K28Z017.datum823.translatedRoot Elkies28.K28Z017.datum824.translatedRoot Elkies28.K28Z017.datum825.translatedRoot
    Elkies28.K28Z017.datum823.exponent Elkies28.K28Z017.datum824.exponent Elkies28.K28Z017.datum825.exponent
    Elkies28.K28Z017.datum823.root Elkies28.K28Z017.datum824.root Elkies28.K28Z017.datum825.root
    65240 65241 65242
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum823 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum823 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum823 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum823 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum823 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65240, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum824 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum824 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum824 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum824 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum824 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65241, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum825 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum825 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum825 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum825 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum825 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65242, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144514) =
      [(65240, 2), (65241, 2), (65242, 2)])

/-- Fully split scalar CSR row 144515, above 820399. -/
theorem row_144515 : ordinaryPi (FullData.A.row (144515 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 820399) := ⟨Elkies28.K28Z017.datum829.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144515 : Fin 149155) 820399
    Elkies28.K28Z017.datum829.translatedRoot Elkies28.K28Z017.datum830.translatedRoot Elkies28.K28Z017.datum831.translatedRoot
    Elkies28.K28Z017.datum829.exponent Elkies28.K28Z017.datum830.exponent Elkies28.K28Z017.datum831.exponent
    Elkies28.K28Z017.datum829.root Elkies28.K28Z017.datum830.root Elkies28.K28Z017.datum831.root
    65246 65247 65248
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum829 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum829 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum829 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum829 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum829 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65246, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum830 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum830 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum830 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum830 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum830 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65247, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum831 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum831 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum831 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum831 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum831 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65248, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144515) =
      [(65246, 2), (65247, 2), (65248, 2)])

/-- Fully split scalar CSR row 144516, above 820537. -/
theorem row_144516 : ordinaryPi (FullData.A.row (144516 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 820537) := ⟨Elkies28.K28Z017.datum835.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144516 : Fin 149155) 820537
    Elkies28.K28Z017.datum835.translatedRoot Elkies28.K28Z017.datum836.translatedRoot Elkies28.K28Z017.datum837.translatedRoot
    Elkies28.K28Z017.datum835.exponent Elkies28.K28Z017.datum836.exponent Elkies28.K28Z017.datum837.exponent
    Elkies28.K28Z017.datum835.root Elkies28.K28Z017.datum836.root Elkies28.K28Z017.datum837.root
    65252 65253 65254
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum835 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum835 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum835 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum835 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum835 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65252, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum836 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum836 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum836 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum836 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum836 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65253, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum837 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum837 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum837 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum837 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum837 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65254, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144516) =
      [(65252, 2), (65253, 2), (65254, 2)])

/-- Fully split scalar CSR row 144517, above 820577. -/
theorem row_144517 : ordinaryPi (FullData.A.row (144517 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 820577) := ⟨Elkies28.K28Z017.datum839.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144517 : Fin 149155) 820577
    Elkies28.K28Z017.datum839.translatedRoot Elkies28.K28Z017.datum840.translatedRoot Elkies28.K28Z017.datum841.translatedRoot
    Elkies28.K28Z017.datum839.exponent Elkies28.K28Z017.datum840.exponent Elkies28.K28Z017.datum841.exponent
    Elkies28.K28Z017.datum839.root Elkies28.K28Z017.datum840.root Elkies28.K28Z017.datum841.root
    65256 65257 65258
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum839 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum839 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum839 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum839 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum839 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65256, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum840 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum840 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum840 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum840 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum840 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65257, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum841 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum841 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum841 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum841 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum841 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65258, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144517) =
      [(65256, 2), (65257, 2), (65258, 2)])

/-- Fully split scalar CSR row 144518, above 820649. -/
theorem row_144518 : ordinaryPi (FullData.A.row (144518 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 820649) := ⟨Elkies28.K28Z017.datum845.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144518 : Fin 149155) 820649
    Elkies28.K28Z017.datum845.translatedRoot Elkies28.K28Z017.datum846.translatedRoot Elkies28.K28Z017.datum847.translatedRoot
    Elkies28.K28Z017.datum845.exponent Elkies28.K28Z017.datum846.exponent Elkies28.K28Z017.datum847.exponent
    Elkies28.K28Z017.datum845.root Elkies28.K28Z017.datum846.root Elkies28.K28Z017.datum847.root
    65262 65263 65264
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum845 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum845 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum845 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum845 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum845 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65262, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum846 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum846 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum846 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum846 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum846 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65263, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum847 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum847 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum847 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum847 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum847 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65264, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144518) =
      [(65262, 2), (65263, 2), (65264, 2)])

/-- Fully split scalar CSR row 144519, above 820691. -/
theorem row_144519 : ordinaryPi (FullData.A.row (144519 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 820691) := ⟨Elkies28.K28Z017.datum850.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144519 : Fin 149155) 820691
    Elkies28.K28Z017.datum850.translatedRoot Elkies28.K28Z017.datum851.translatedRoot Elkies28.K28Z017.datum852.translatedRoot
    Elkies28.K28Z017.datum850.exponent Elkies28.K28Z017.datum851.exponent Elkies28.K28Z017.datum852.exponent
    Elkies28.K28Z017.datum850.root Elkies28.K28Z017.datum851.root Elkies28.K28Z017.datum852.root
    65267 65268 65269
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum850 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum850 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum850 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum850 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum850 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65267, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum851 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum851 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum851 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum851 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum851 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65268, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum852 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum852 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum852 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum852 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum852 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65269, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144519) =
      [(65267, 2), (65268, 2), (65269, 2)])

/-- Fully split scalar CSR row 144520, above 820733. -/
theorem row_144520 : ordinaryPi (FullData.A.row (144520 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 820733) := ⟨Elkies28.K28Z017.datum854.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144520 : Fin 149155) 820733
    Elkies28.K28Z017.datum854.translatedRoot Elkies28.K28Z017.datum855.translatedRoot Elkies28.K28Z017.datum856.translatedRoot
    Elkies28.K28Z017.datum854.exponent Elkies28.K28Z017.datum855.exponent Elkies28.K28Z017.datum856.exponent
    Elkies28.K28Z017.datum854.root Elkies28.K28Z017.datum855.root Elkies28.K28Z017.datum856.root
    65271 65272 65273
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum854 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum854 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum854 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum854 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum854 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65271, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum855 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum855 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum855 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum855 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum855 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65272, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum856 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum856 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum856 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum856 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum856 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65273, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144520) =
      [(65271, 2), (65272, 2), (65273, 2)])

/-- Fully split scalar CSR row 144521, above 820747. -/
theorem row_144521 : ordinaryPi (FullData.A.row (144521 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 820747) := ⟨Elkies28.K28Z017.datum857.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144521 : Fin 149155) 820747
    Elkies28.K28Z017.datum857.translatedRoot Elkies28.K28Z017.datum858.translatedRoot Elkies28.K28Z017.datum859.translatedRoot
    Elkies28.K28Z017.datum857.exponent Elkies28.K28Z017.datum858.exponent Elkies28.K28Z017.datum859.exponent
    Elkies28.K28Z017.datum857.root Elkies28.K28Z017.datum858.root Elkies28.K28Z017.datum859.root
    65274 65275 65276
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum857 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum857 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum857 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum857 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum857 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65274, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum858 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum858 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum858 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum858 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum858 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65275, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum859 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum859 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum859 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum859 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum859 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65276, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144521) =
      [(65274, 2), (65275, 2), (65276, 2)])

/-- Fully split scalar CSR row 144522, above 820957. -/
theorem row_144522 : ordinaryPi (FullData.A.row (144522 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 820957) := ⟨Elkies28.K28Z017.datum870.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144522 : Fin 149155) 820957
    Elkies28.K28Z017.datum870.translatedRoot Elkies28.K28Z017.datum871.translatedRoot Elkies28.K28Z017.datum872.translatedRoot
    Elkies28.K28Z017.datum870.exponent Elkies28.K28Z017.datum871.exponent Elkies28.K28Z017.datum872.exponent
    Elkies28.K28Z017.datum870.root Elkies28.K28Z017.datum871.root Elkies28.K28Z017.datum872.root
    65287 65288 65289
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum870 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum870 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum870 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum870 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum870 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65287, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum871 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum871 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum871 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum871 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum871 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65288, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum872 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum872 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum872 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum872 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum872 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65289, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144522) =
      [(65287, 2), (65288, 2), (65289, 2)])

/-- Fully split scalar CSR row 144523, above 821027. -/
theorem row_144523 : ordinaryPi (FullData.A.row (144523 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 821027) := ⟨Elkies28.K28Z017.datum877.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144523 : Fin 149155) 821027
    Elkies28.K28Z017.datum877.translatedRoot Elkies28.K28Z017.datum878.translatedRoot Elkies28.K28Z017.datum879.translatedRoot
    Elkies28.K28Z017.datum877.exponent Elkies28.K28Z017.datum878.exponent Elkies28.K28Z017.datum879.exponent
    Elkies28.K28Z017.datum877.root Elkies28.K28Z017.datum878.root Elkies28.K28Z017.datum879.root
    65294 65295 65296
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum877 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum877 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum877 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum877 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum877 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65294, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum878 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum878 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum878 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum878 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum878 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65295, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum879 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum879 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum879 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum879 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum879 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65296, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144523) =
      [(65294, 2), (65295, 2), (65296, 2)])

/-- Fully split scalar CSR row 144524, above 821101. -/
theorem row_144524 : ordinaryPi (FullData.A.row (144524 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 821101) := ⟨Elkies28.K28Z017.datum884.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144524 : Fin 149155) 821101
    Elkies28.K28Z017.datum884.translatedRoot Elkies28.K28Z017.datum885.translatedRoot Elkies28.K28Z017.datum886.translatedRoot
    Elkies28.K28Z017.datum884.exponent Elkies28.K28Z017.datum885.exponent Elkies28.K28Z017.datum886.exponent
    Elkies28.K28Z017.datum884.root Elkies28.K28Z017.datum885.root Elkies28.K28Z017.datum886.root
    65301 65302 65303
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum884 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum884 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum884 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum884 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum884 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65301, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum885 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum885 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum885 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum885 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum885 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65302, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum886 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum886 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum886 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum886 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum886 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65303, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144524) =
      [(65301, 2), (65302, 2), (65303, 2)])

/-- Fully split scalar CSR row 144525, above 821113. -/
theorem row_144525 : ordinaryPi (FullData.A.row (144525 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 821113) := ⟨Elkies28.K28Z017.datum887.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144525 : Fin 149155) 821113
    Elkies28.K28Z017.datum887.translatedRoot Elkies28.K28Z017.datum888.translatedRoot Elkies28.K28Z017.datum889.translatedRoot
    Elkies28.K28Z017.datum887.exponent Elkies28.K28Z017.datum888.exponent Elkies28.K28Z017.datum889.exponent
    Elkies28.K28Z017.datum887.root Elkies28.K28Z017.datum888.root Elkies28.K28Z017.datum889.root
    65304 65305 65306
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum887 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum887 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum887 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum887 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum887 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65304, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum888 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum888 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum888 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum888 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum888 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65305, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum889 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum889 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum889 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum889 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum889 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65306, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144525) =
      [(65304, 2), (65305, 2), (65306, 2)])

/-- Fully split scalar CSR row 144526, above 821167. -/
theorem row_144526 : ordinaryPi (FullData.A.row (144526 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 821167) := ⟨Elkies28.K28Z017.datum893.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144526 : Fin 149155) 821167
    Elkies28.K28Z017.datum893.translatedRoot Elkies28.K28Z017.datum894.translatedRoot Elkies28.K28Z017.datum895.translatedRoot
    Elkies28.K28Z017.datum893.exponent Elkies28.K28Z017.datum894.exponent Elkies28.K28Z017.datum895.exponent
    Elkies28.K28Z017.datum893.root Elkies28.K28Z017.datum894.root Elkies28.K28Z017.datum895.root
    65310 65311 65312
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum893 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum893 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum893 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum893 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum893 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65310, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum894 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum894 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum894 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum894 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum894 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65311, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum895 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum895 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum895 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum895 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum895 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65312, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144526) =
      [(65310, 2), (65311, 2), (65312, 2)])

/-- Fully split scalar CSR row 144527, above 821207. -/
theorem row_144527 : ordinaryPi (FullData.A.row (144527 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 821207) := ⟨Elkies28.K28Z017.datum897.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144527 : Fin 149155) 821207
    Elkies28.K28Z017.datum897.translatedRoot Elkies28.K28Z017.datum898.translatedRoot Elkies28.K28Z017.datum899.translatedRoot
    Elkies28.K28Z017.datum897.exponent Elkies28.K28Z017.datum898.exponent Elkies28.K28Z017.datum899.exponent
    Elkies28.K28Z017.datum897.root Elkies28.K28Z017.datum898.root Elkies28.K28Z017.datum899.root
    65314 65315 65316
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum897 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum897 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum897 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum897 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum897 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65314, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum898 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum898 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum898 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum898 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum898 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65315, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum899 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum899 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum899 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum899 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum899 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65316, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144527) =
      [(65314, 2), (65315, 2), (65316, 2)])

/-- Fully split scalar CSR row 144528, above 821209. -/
theorem row_144528 : ordinaryPi (FullData.A.row (144528 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 821209) := ⟨Elkies28.K28Z017.datum900.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144528 : Fin 149155) 821209
    Elkies28.K28Z017.datum900.translatedRoot Elkies28.K28Z017.datum901.translatedRoot Elkies28.K28Z017.datum902.translatedRoot
    Elkies28.K28Z017.datum900.exponent Elkies28.K28Z017.datum901.exponent Elkies28.K28Z017.datum902.exponent
    Elkies28.K28Z017.datum900.root Elkies28.K28Z017.datum901.root Elkies28.K28Z017.datum902.root
    65317 65318 65319
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum900 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum900 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum900 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum900 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum900 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65317, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum901 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum901 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum901 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum901 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum901 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65318, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum902 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum902 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum902 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum902 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum902 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65319, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144528) =
      [(65317, 2), (65318, 2), (65319, 2)])

/-- Fully split scalar CSR row 144529, above 821291. -/
theorem row_144529 : ordinaryPi (FullData.A.row (144529 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 821291) := ⟨Elkies28.K28Z017.datum905.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144529 : Fin 149155) 821291
    Elkies28.K28Z017.datum905.translatedRoot Elkies28.K28Z017.datum906.translatedRoot Elkies28.K28Z017.datum907.translatedRoot
    Elkies28.K28Z017.datum905.exponent Elkies28.K28Z017.datum906.exponent Elkies28.K28Z017.datum907.exponent
    Elkies28.K28Z017.datum905.root Elkies28.K28Z017.datum906.root Elkies28.K28Z017.datum907.root
    65322 65323 65324
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum905 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum905 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum905 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum905 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum905 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65322, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum906 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum906 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum906 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum906 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum906 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65323, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum907 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum907 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum907 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum907 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum907 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65324, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144529) =
      [(65322, 2), (65323, 2), (65324, 2)])

/-- Fully split scalar CSR row 144530, above 821477. -/
theorem row_144530 : ordinaryPi (FullData.A.row (144530 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 821477) := ⟨Elkies28.K28Z017.datum915.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144530 : Fin 149155) 821477
    Elkies28.K28Z017.datum915.translatedRoot Elkies28.K28Z017.datum916.translatedRoot Elkies28.K28Z017.datum917.translatedRoot
    Elkies28.K28Z017.datum915.exponent Elkies28.K28Z017.datum916.exponent Elkies28.K28Z017.datum917.exponent
    Elkies28.K28Z017.datum915.root Elkies28.K28Z017.datum916.root Elkies28.K28Z017.datum917.root
    65332 65333 65334
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum915 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum915 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum915 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum915 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum915 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65332, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum916 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum916 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum916 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum916 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum916 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65333, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum917 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum917 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum917 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum917 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum917 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65334, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144530) =
      [(65332, 2), (65333, 2), (65334, 2)])

/-- Fully split scalar CSR row 144531, above 821507. -/
theorem row_144531 : ordinaryPi (FullData.A.row (144531 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 821507) := ⟨Elkies28.K28Z017.datum920.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144531 : Fin 149155) 821507
    Elkies28.K28Z017.datum920.translatedRoot Elkies28.K28Z017.datum921.translatedRoot Elkies28.K28Z017.datum922.translatedRoot
    Elkies28.K28Z017.datum920.exponent Elkies28.K28Z017.datum921.exponent Elkies28.K28Z017.datum922.exponent
    Elkies28.K28Z017.datum920.root Elkies28.K28Z017.datum921.root Elkies28.K28Z017.datum922.root
    65337 65338 65339
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum920 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum920 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum920 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum920 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum920 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65337, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum921 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum921 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum921 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum921 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum921 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum922 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum922 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum922 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum922 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum922 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65339, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144531) =
      [(65337, 2), (65338, 2), (65339, 2)])

/-- Fully split scalar CSR row 144532, above 821551. -/
theorem row_144532 : ordinaryPi (FullData.A.row (144532 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 821551) := ⟨Elkies28.K28Z017.datum924.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144532 : Fin 149155) 821551
    Elkies28.K28Z017.datum924.translatedRoot Elkies28.K28Z017.datum925.translatedRoot Elkies28.K28Z017.datum926.translatedRoot
    Elkies28.K28Z017.datum924.exponent Elkies28.K28Z017.datum925.exponent Elkies28.K28Z017.datum926.exponent
    Elkies28.K28Z017.datum924.root Elkies28.K28Z017.datum925.root Elkies28.K28Z017.datum926.root
    65341 65342 65343
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum924 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum924 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum924 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum924 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum924 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65341, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum925 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum925 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum925 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum925 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum925 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65342, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum926 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum926 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum926 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum926 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum926 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65343, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144532) =
      [(65341, 2), (65342, 2), (65343, 2)])

/-- Fully split scalar CSR row 144533, above 821573. -/
theorem row_144533 : ordinaryPi (FullData.A.row (144533 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 821573) := ⟨Elkies28.K28Z017.datum927.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144533 : Fin 149155) 821573
    Elkies28.K28Z017.datum927.translatedRoot Elkies28.K28Z017.datum928.translatedRoot Elkies28.K28Z017.datum929.translatedRoot
    Elkies28.K28Z017.datum927.exponent Elkies28.K28Z017.datum928.exponent Elkies28.K28Z017.datum929.exponent
    Elkies28.K28Z017.datum927.root Elkies28.K28Z017.datum928.root Elkies28.K28Z017.datum929.root
    65344 65345 65346
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum927 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum927 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum927 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum927 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum927 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65344, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum928 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum928 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum928 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum928 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum928 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65345, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum929 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum929 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum929 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum929 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum929 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65346, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144533) =
      [(65344, 2), (65345, 2), (65346, 2)])

/-- Fully split scalar CSR row 144534, above 821663. -/
theorem row_144534 : ordinaryPi (FullData.A.row (144534 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 821663) := ⟨Elkies28.K28Z017.datum933.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144534 : Fin 149155) 821663
    Elkies28.K28Z017.datum933.translatedRoot Elkies28.K28Z017.datum934.translatedRoot Elkies28.K28Z017.datum935.translatedRoot
    Elkies28.K28Z017.datum933.exponent Elkies28.K28Z017.datum934.exponent Elkies28.K28Z017.datum935.exponent
    Elkies28.K28Z017.datum933.root Elkies28.K28Z017.datum934.root Elkies28.K28Z017.datum935.root
    65350 65351 65352
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum933 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum933 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum933 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum933 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum933 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65350, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum934 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum934 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum934 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum934 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum934 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65351, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum935 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum935 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum935 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum935 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum935 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65352, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144534) =
      [(65350, 2), (65351, 2), (65352, 2)])

/-- Fully split scalar CSR row 144535, above 821801. -/
theorem row_144535 : ordinaryPi (FullData.A.row (144535 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 821801) := ⟨Elkies28.K28Z017.datum939.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144535 : Fin 149155) 821801
    Elkies28.K28Z017.datum939.translatedRoot Elkies28.K28Z017.datum940.translatedRoot Elkies28.K28Z017.datum941.translatedRoot
    Elkies28.K28Z017.datum939.exponent Elkies28.K28Z017.datum940.exponent Elkies28.K28Z017.datum941.exponent
    Elkies28.K28Z017.datum939.root Elkies28.K28Z017.datum940.root Elkies28.K28Z017.datum941.root
    65356 65357 65358
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum939 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum939 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum939 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum939 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum939 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65356, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum940 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum940 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum940 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum940 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum940 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65357, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum941 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum941 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum941 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum941 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum941 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65358, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144535) =
      [(65356, 2), (65357, 2), (65358, 2)])

/-- Fully split scalar CSR row 144536, above 821819. -/
theorem row_144536 : ordinaryPi (FullData.A.row (144536 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 821819) := ⟨Elkies28.K28Z017.datum944.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144536 : Fin 149155) 821819
    Elkies28.K28Z017.datum944.translatedRoot Elkies28.K28Z017.datum945.translatedRoot Elkies28.K28Z017.datum946.translatedRoot
    Elkies28.K28Z017.datum944.exponent Elkies28.K28Z017.datum945.exponent Elkies28.K28Z017.datum946.exponent
    Elkies28.K28Z017.datum944.root Elkies28.K28Z017.datum945.root Elkies28.K28Z017.datum946.root
    65361 65362 65363
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum944 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum944 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum944 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum944 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum944 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65361, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum945 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum945 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum945 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum945 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum945 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65362, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum946 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum946 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum946 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum946 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum946 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65363, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144536) =
      [(65361, 2), (65362, 2), (65363, 2)])

/-- Fully split scalar CSR row 144537, above 821857. -/
theorem row_144537 : ordinaryPi (FullData.A.row (144537 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 821857) := ⟨Elkies28.K28Z017.datum949.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144537 : Fin 149155) 821857
    Elkies28.K28Z017.datum949.translatedRoot Elkies28.K28Z017.datum950.translatedRoot Elkies28.K28Z017.datum951.translatedRoot
    Elkies28.K28Z017.datum949.exponent Elkies28.K28Z017.datum950.exponent Elkies28.K28Z017.datum951.exponent
    Elkies28.K28Z017.datum949.root Elkies28.K28Z017.datum950.root Elkies28.K28Z017.datum951.root
    65366 65367 65368
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum949 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum949 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum949 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum949 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum949 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65366, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum950 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum950 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum950 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum950 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum950 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65367, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum951 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum951 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum951 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum951 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum951 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65368, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144537) =
      [(65366, 2), (65367, 2), (65368, 2)])

/-- Fully split scalar CSR row 144538, above 822007. -/
theorem row_144538 : ordinaryPi (FullData.A.row (144538 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 822007) := ⟨Elkies28.K28Z017.datum957.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144538 : Fin 149155) 822007
    Elkies28.K28Z017.datum957.translatedRoot Elkies28.K28Z017.datum958.translatedRoot Elkies28.K28Z017.datum959.translatedRoot
    Elkies28.K28Z017.datum957.exponent Elkies28.K28Z017.datum958.exponent Elkies28.K28Z017.datum959.exponent
    Elkies28.K28Z017.datum957.root Elkies28.K28Z017.datum958.root Elkies28.K28Z017.datum959.root
    65374 65375 65376
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum957 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum957 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum957 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum957 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum957 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65374, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum958 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum958 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum958 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum958 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum958 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65375, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum959 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum959 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum959 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum959 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum959 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65376, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144538) =
      [(65374, 2), (65375, 2), (65376, 2)])

/-- Fully split scalar CSR row 144539, above 822013. -/
theorem row_144539 : ordinaryPi (FullData.A.row (144539 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 822013) := ⟨Elkies28.K28Z017.datum961.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144539 : Fin 149155) 822013
    Elkies28.K28Z017.datum961.translatedRoot Elkies28.K28Z017.datum962.translatedRoot Elkies28.K28Z017.datum963.translatedRoot
    Elkies28.K28Z017.datum961.exponent Elkies28.K28Z017.datum962.exponent Elkies28.K28Z017.datum963.exponent
    Elkies28.K28Z017.datum961.root Elkies28.K28Z017.datum962.root Elkies28.K28Z017.datum963.root
    65378 65379 65380
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum961 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum961 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum961 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum961 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum961 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65378, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum962 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum962 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum962 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum962 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum962 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65379, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum963 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum963 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum963 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum963 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum963 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65380, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144539) =
      [(65378, 2), (65379, 2), (65380, 2)])

/-- Fully split scalar CSR row 144540, above 822067. -/
theorem row_144540 : ordinaryPi (FullData.A.row (144540 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 822067) := ⟨Elkies28.K28Z017.datum966.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144540 : Fin 149155) 822067
    Elkies28.K28Z017.datum966.translatedRoot Elkies28.K28Z017.datum967.translatedRoot Elkies28.K28Z017.datum968.translatedRoot
    Elkies28.K28Z017.datum966.exponent Elkies28.K28Z017.datum967.exponent Elkies28.K28Z017.datum968.exponent
    Elkies28.K28Z017.datum966.root Elkies28.K28Z017.datum967.root Elkies28.K28Z017.datum968.root
    65383 65384 65385
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum966 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum966 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum966 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum966 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum966 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65383, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum967 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum967 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum967 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum967 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum967 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65384, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum968 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum968 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum968 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum968 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum968 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65385, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144540) =
      [(65383, 2), (65384, 2), (65385, 2)])

/-- Fully split scalar CSR row 144541, above 822079. -/
theorem row_144541 : ordinaryPi (FullData.A.row (144541 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 822079) := ⟨Elkies28.K28Z017.datum969.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144541 : Fin 149155) 822079
    Elkies28.K28Z017.datum969.translatedRoot Elkies28.K28Z017.datum970.translatedRoot Elkies28.K28Z017.datum971.translatedRoot
    Elkies28.K28Z017.datum969.exponent Elkies28.K28Z017.datum970.exponent Elkies28.K28Z017.datum971.exponent
    Elkies28.K28Z017.datum969.root Elkies28.K28Z017.datum970.root Elkies28.K28Z017.datum971.root
    65386 65387 65388
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum969 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum969 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum969 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum969 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum969 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65386, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum970 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum970 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum970 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum970 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum970 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65387, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum971 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum971 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum971 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum971 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum971 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65388, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144541) =
      [(65386, 2), (65387, 2), (65388, 2)])

/-- Fully split scalar CSR row 144542, above 822229. -/
theorem row_144542 : ordinaryPi (FullData.A.row (144542 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 822229) := ⟨Elkies28.K28Z017.datum977.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144542 : Fin 149155) 822229
    Elkies28.K28Z017.datum977.translatedRoot Elkies28.K28Z017.datum978.translatedRoot Elkies28.K28Z017.datum979.translatedRoot
    Elkies28.K28Z017.datum977.exponent Elkies28.K28Z017.datum978.exponent Elkies28.K28Z017.datum979.exponent
    Elkies28.K28Z017.datum977.root Elkies28.K28Z017.datum978.root Elkies28.K28Z017.datum979.root
    65394 65395 65396
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum977 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum977 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum977 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum977 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum977 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65394, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum978 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum978 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum978 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum978 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum978 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65395, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum979 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum979 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum979 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum979 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum979 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65396, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144542) =
      [(65394, 2), (65395, 2), (65396, 2)])

/-- Fully split scalar CSR row 144543, above 822253. -/
theorem row_144543 : ordinaryPi (FullData.A.row (144543 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 822253) := ⟨Elkies28.K28Z017.datum981.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144543 : Fin 149155) 822253
    Elkies28.K28Z017.datum981.translatedRoot Elkies28.K28Z017.datum982.translatedRoot Elkies28.K28Z017.datum983.translatedRoot
    Elkies28.K28Z017.datum981.exponent Elkies28.K28Z017.datum982.exponent Elkies28.K28Z017.datum983.exponent
    Elkies28.K28Z017.datum981.root Elkies28.K28Z017.datum982.root Elkies28.K28Z017.datum983.root
    65398 65399 65400
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum981 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum981 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum981 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum981 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum981 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65398, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum982 ∈ Elkies28.K28C326.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum982 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum982 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum982 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum982 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65399, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum983 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum983 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum983 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum983 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum983 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65400, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144543) =
      [(65398, 2), (65399, 2), (65400, 2)])

/-- Fully split scalar CSR row 144544, above 822361. -/
theorem row_144544 : ordinaryPi (FullData.A.row (144544 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 822361) := ⟨Elkies28.K28Z017.datum989.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144544 : Fin 149155) 822361
    Elkies28.K28Z017.datum989.translatedRoot Elkies28.K28Z017.datum990.translatedRoot Elkies28.K28Z017.datum991.translatedRoot
    Elkies28.K28Z017.datum989.exponent Elkies28.K28Z017.datum990.exponent Elkies28.K28Z017.datum991.exponent
    Elkies28.K28Z017.datum989.root Elkies28.K28Z017.datum990.root Elkies28.K28Z017.datum991.root
    65406 65407 65408
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum989 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum989 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum989 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum989 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum989 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65406, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum990 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum990 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum990 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum990 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum990 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65407, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum991 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum991 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum991 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum991 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum991 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65408, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144544) =
      [(65406, 2), (65407, 2), (65408, 2)])

/-- Fully split scalar CSR row 144545, above 822383. -/
theorem row_144545 : ordinaryPi (FullData.A.row (144545 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 822383) := ⟨Elkies28.K28Z017.datum993.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144545 : Fin 149155) 822383
    Elkies28.K28Z017.datum993.translatedRoot Elkies28.K28Z017.datum994.translatedRoot Elkies28.K28Z017.datum995.translatedRoot
    Elkies28.K28Z017.datum993.exponent Elkies28.K28Z017.datum994.exponent Elkies28.K28Z017.datum995.exponent
    Elkies28.K28Z017.datum993.root Elkies28.K28Z017.datum994.root Elkies28.K28Z017.datum995.root
    65410 65411 65412
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum993 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum993 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum993 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum993 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum993 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65410, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum994 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum994 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum994 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum994 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum994 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65411, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum995 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum995 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum995 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum995 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum995 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65412, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144545) =
      [(65410, 2), (65411, 2), (65412, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
