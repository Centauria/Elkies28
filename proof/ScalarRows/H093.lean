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
/-- Fully split scalar CSR row 142946, above 693701. -/
theorem row_142946 : ordinaryPi (FullData.A.row (142946 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 693701) := ⟨Elkies28.K28Z008.datum465.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142946 : Fin 149155) 693701
    Elkies28.K28Z008.datum465.translatedRoot Elkies28.K28Z008.datum466.translatedRoot Elkies28.K28Z008.datum467.translatedRoot
    Elkies28.K28Z008.datum465.exponent Elkies28.K28Z008.datum466.exponent Elkies28.K28Z008.datum467.exponent
    Elkies28.K28Z008.datum465.root Elkies28.K28Z008.datum466.root Elkies28.K28Z008.datum467.root
    55882 55883 55884
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum465 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum465 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum465 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum465 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum465 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55882, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum466 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum466 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum466 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum466 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum466 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55883, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum467 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum467 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum467 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum467 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum467 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55884, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142946) =
      [(55882, 2), (55883, 2), (55884, 2)])

/-- Fully split scalar CSR row 142947, above 693727. -/
theorem row_142947 : ordinaryPi (FullData.A.row (142947 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 693727) := ⟨Elkies28.K28Z008.datum468.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142947 : Fin 149155) 693727
    Elkies28.K28Z008.datum468.translatedRoot Elkies28.K28Z008.datum469.translatedRoot Elkies28.K28Z008.datum470.translatedRoot
    Elkies28.K28Z008.datum468.exponent Elkies28.K28Z008.datum469.exponent Elkies28.K28Z008.datum470.exponent
    Elkies28.K28Z008.datum468.root Elkies28.K28Z008.datum469.root Elkies28.K28Z008.datum470.root
    55885 55886 55887
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum468 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum468 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum468 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum468 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum468 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55885, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum469 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum469 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum469 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum469 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum469 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55886, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum470 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum470 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum470 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum470 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum470 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55887, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142947) =
      [(55885, 2), (55886, 2), (55887, 2)])

/-- Fully split scalar CSR row 142948, above 693739. -/
theorem row_142948 : ordinaryPi (FullData.A.row (142948 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 693739) := ⟨Elkies28.K28Z008.datum472.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142948 : Fin 149155) 693739
    Elkies28.K28Z008.datum472.translatedRoot Elkies28.K28Z008.datum473.translatedRoot Elkies28.K28Z008.datum474.translatedRoot
    Elkies28.K28Z008.datum472.exponent Elkies28.K28Z008.datum473.exponent Elkies28.K28Z008.datum474.exponent
    Elkies28.K28Z008.datum472.root Elkies28.K28Z008.datum473.root Elkies28.K28Z008.datum474.root
    55889 55890 55891
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum472 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum472 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum472 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum472 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum472 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55889, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum473 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum473 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum473 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum473 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum473 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55890, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum474 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum474 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum474 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum474 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum474 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55891, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142948) =
      [(55889, 2), (55890, 2), (55891, 2)])

/-- Fully split scalar CSR row 142949, above 693743. -/
theorem row_142949 : ordinaryPi (FullData.A.row (142949 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 693743) := ⟨Elkies28.K28Z008.datum475.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142949 : Fin 149155) 693743
    Elkies28.K28Z008.datum475.translatedRoot Elkies28.K28Z008.datum476.translatedRoot Elkies28.K28Z008.datum477.translatedRoot
    Elkies28.K28Z008.datum475.exponent Elkies28.K28Z008.datum476.exponent Elkies28.K28Z008.datum477.exponent
    Elkies28.K28Z008.datum475.root Elkies28.K28Z008.datum476.root Elkies28.K28Z008.datum477.root
    55892 55893 55894
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum475 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum475 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum475 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum475 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum475 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55892, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum476 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum476 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum476 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum476 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum476 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55893, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum477 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum477 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum477 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum477 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum477 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55894, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142949) =
      [(55892, 2), (55893, 2), (55894, 2)])

/-- Fully split scalar CSR row 142950, above 693877. -/
theorem row_142950 : ordinaryPi (FullData.A.row (142950 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 693877) := ⟨Elkies28.K28Z008.datum485.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142950 : Fin 149155) 693877
    Elkies28.K28Z008.datum485.translatedRoot Elkies28.K28Z008.datum486.translatedRoot Elkies28.K28Z008.datum487.translatedRoot
    Elkies28.K28Z008.datum485.exponent Elkies28.K28Z008.datum486.exponent Elkies28.K28Z008.datum487.exponent
    Elkies28.K28Z008.datum485.root Elkies28.K28Z008.datum486.root Elkies28.K28Z008.datum487.root
    55902 55903 55904
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum485 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum485 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum485 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum485 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum485 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55902, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum486 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum486 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum486 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum486 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum486 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55903, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum487 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum487 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum487 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum487 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum487 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55904, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142950) =
      [(55902, 2), (55903, 2), (55904, 2)])

/-- Fully split scalar CSR row 142951, above 693881. -/
theorem row_142951 : ordinaryPi (FullData.A.row (142951 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 693881) := ⟨Elkies28.K28Z008.datum488.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142951 : Fin 149155) 693881
    Elkies28.K28Z008.datum488.translatedRoot Elkies28.K28Z008.datum489.translatedRoot Elkies28.K28Z008.datum490.translatedRoot
    Elkies28.K28Z008.datum488.exponent Elkies28.K28Z008.datum489.exponent Elkies28.K28Z008.datum490.exponent
    Elkies28.K28Z008.datum488.root Elkies28.K28Z008.datum489.root Elkies28.K28Z008.datum490.root
    55905 55906 55907
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum488 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum488 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum488 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum488 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum488 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55905, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum489 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum489 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum489 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum489 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum489 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55906, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum490 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum490 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum490 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum490 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum490 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55907, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142951) =
      [(55905, 2), (55906, 2), (55907, 2)])

/-- Fully split scalar CSR row 142952, above 694069. -/
theorem row_142952 : ordinaryPi (FullData.A.row (142952 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 694069) := ⟨Elkies28.K28Z008.datum496.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142952 : Fin 149155) 694069
    Elkies28.K28Z008.datum496.translatedRoot Elkies28.K28Z008.datum497.translatedRoot Elkies28.K28Z008.datum498.translatedRoot
    Elkies28.K28Z008.datum496.exponent Elkies28.K28Z008.datum497.exponent Elkies28.K28Z008.datum498.exponent
    Elkies28.K28Z008.datum496.root Elkies28.K28Z008.datum497.root Elkies28.K28Z008.datum498.root
    55913 55914 55915
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum496 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum496 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum496 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum496 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum496 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55913, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum497 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum497 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum497 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum497 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum497 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55914, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum498 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum498 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum498 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum498 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum498 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55915, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142952) =
      [(55913, 2), (55914, 2), (55915, 2)])

/-- Fully split scalar CSR row 142953, above 694081. -/
theorem row_142953 : ordinaryPi (FullData.A.row (142953 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 694081) := ⟨Elkies28.K28Z008.datum500.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142953 : Fin 149155) 694081
    Elkies28.K28Z008.datum500.translatedRoot Elkies28.K28Z008.datum501.translatedRoot Elkies28.K28Z008.datum502.translatedRoot
    Elkies28.K28Z008.datum500.exponent Elkies28.K28Z008.datum501.exponent Elkies28.K28Z008.datum502.exponent
    Elkies28.K28Z008.datum500.root Elkies28.K28Z008.datum501.root Elkies28.K28Z008.datum502.root
    55917 55918 55919
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum500 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum500 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum500 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum500 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum500 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55917, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum501 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum501 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum501 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum501 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum501 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55918, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum502 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum502 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum502 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum502 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum502 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55919, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142953) =
      [(55917, 2), (55918, 2), (55919, 2)])

/-- Fully split scalar CSR row 142954, above 694189. -/
theorem row_142954 : ordinaryPi (FullData.A.row (142954 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 694189) := ⟨Elkies28.K28Z008.datum506.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142954 : Fin 149155) 694189
    Elkies28.K28Z008.datum506.translatedRoot Elkies28.K28Z008.datum507.translatedRoot Elkies28.K28Z008.datum508.translatedRoot
    Elkies28.K28Z008.datum506.exponent Elkies28.K28Z008.datum507.exponent Elkies28.K28Z008.datum508.exponent
    Elkies28.K28Z008.datum506.root Elkies28.K28Z008.datum507.root Elkies28.K28Z008.datum508.root
    55923 55924 55925
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum506 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum506 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum506 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum506 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum506 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55923, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum507 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum507 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum507 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum507 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum507 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55924, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum508 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum508 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum508 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum508 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum508 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55925, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142954) =
      [(55923, 2), (55924, 2), (55925, 2)])

/-- Fully split scalar CSR row 142955, above 694193. -/
theorem row_142955 : ordinaryPi (FullData.A.row (142955 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 694193) := ⟨Elkies28.K28Z008.datum509.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142955 : Fin 149155) 694193
    Elkies28.K28Z008.datum509.translatedRoot Elkies28.K28Z008.datum510.translatedRoot Elkies28.K28Z008.datum511.translatedRoot
    Elkies28.K28Z008.datum509.exponent Elkies28.K28Z008.datum510.exponent Elkies28.K28Z008.datum511.exponent
    Elkies28.K28Z008.datum509.root Elkies28.K28Z008.datum510.root Elkies28.K28Z008.datum511.root
    55926 55927 55928
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum509 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum509 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum509 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum509 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum509 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55926, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum510 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum510 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum510 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum510 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum510 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55927, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum511 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum511 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum511 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum511 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum511 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55928, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142955) =
      [(55926, 2), (55927, 2), (55928, 2)])

/-- Fully split scalar CSR row 142956, above 694201. -/
theorem row_142956 : ordinaryPi (FullData.A.row (142956 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 694201) := ⟨Elkies28.K28Z008.datum512.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142956 : Fin 149155) 694201
    Elkies28.K28Z008.datum512.translatedRoot Elkies28.K28Z008.datum513.translatedRoot Elkies28.K28Z008.datum514.translatedRoot
    Elkies28.K28Z008.datum512.exponent Elkies28.K28Z008.datum513.exponent Elkies28.K28Z008.datum514.exponent
    Elkies28.K28Z008.datum512.root Elkies28.K28Z008.datum513.root Elkies28.K28Z008.datum514.root
    55929 55930 55931
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum512 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum512 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum512 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum512 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum512 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55929, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum513 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum513 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum513 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum513 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum513 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55930, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum514 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum514 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum514 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum514 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum514 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55931, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142956) =
      [(55929, 2), (55930, 2), (55931, 2)])

/-- Fully split scalar CSR row 142957, above 694223. -/
theorem row_142957 : ordinaryPi (FullData.A.row (142957 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 694223) := ⟨Elkies28.K28Z008.datum516.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142957 : Fin 149155) 694223
    Elkies28.K28Z008.datum516.translatedRoot Elkies28.K28Z008.datum517.translatedRoot Elkies28.K28Z008.datum518.translatedRoot
    Elkies28.K28Z008.datum516.exponent Elkies28.K28Z008.datum517.exponent Elkies28.K28Z008.datum518.exponent
    Elkies28.K28Z008.datum516.root Elkies28.K28Z008.datum517.root Elkies28.K28Z008.datum518.root
    55933 55934 55935
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum516 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum516 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum516 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum516 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum516 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55933, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum517 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum517 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum517 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum517 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum517 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum518 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum518 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum518 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum518 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum518 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55935, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142957) =
      [(55933, 2), (55934, 2), (55935, 2)])

/-- Fully split scalar CSR row 142958, above 694319. -/
theorem row_142958 : ordinaryPi (FullData.A.row (142958 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 694319) := ⟨Elkies28.K28Z008.datum523.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142958 : Fin 149155) 694319
    Elkies28.K28Z008.datum523.translatedRoot Elkies28.K28Z008.datum524.translatedRoot Elkies28.K28Z008.datum525.translatedRoot
    Elkies28.K28Z008.datum523.exponent Elkies28.K28Z008.datum524.exponent Elkies28.K28Z008.datum525.exponent
    Elkies28.K28Z008.datum523.root Elkies28.K28Z008.datum524.root Elkies28.K28Z008.datum525.root
    55940 55941 55942
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum523 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum523 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum523 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum523 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum523 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55940, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum524 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum524 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum524 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum524 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum524 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55941, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum525 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum525 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum525 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum525 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum525 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55942, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142958) =
      [(55940, 2), (55941, 2), (55942, 2)])

/-- Fully split scalar CSR row 142959, above 694367. -/
theorem row_142959 : ordinaryPi (FullData.A.row (142959 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 694367) := ⟨Elkies28.K28Z008.datum529.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142959 : Fin 149155) 694367
    Elkies28.K28Z008.datum529.translatedRoot Elkies28.K28Z008.datum530.translatedRoot Elkies28.K28Z008.datum531.translatedRoot
    Elkies28.K28Z008.datum529.exponent Elkies28.K28Z008.datum530.exponent Elkies28.K28Z008.datum531.exponent
    Elkies28.K28Z008.datum529.root Elkies28.K28Z008.datum530.root Elkies28.K28Z008.datum531.root
    55946 55947 55948
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum529 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum529 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum529 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum529 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum529 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55946, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum530 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum530 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum530 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum530 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum530 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55947, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum531 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum531 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum531 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum531 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum531 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55948, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142959) =
      [(55946, 2), (55947, 2), (55948, 2)])

/-- Fully split scalar CSR row 142960, above 694373. -/
theorem row_142960 : ordinaryPi (FullData.A.row (142960 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 694373) := ⟨Elkies28.K28Z008.datum532.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142960 : Fin 149155) 694373
    Elkies28.K28Z008.datum532.translatedRoot Elkies28.K28Z008.datum533.translatedRoot Elkies28.K28Z008.datum534.translatedRoot
    Elkies28.K28Z008.datum532.exponent Elkies28.K28Z008.datum533.exponent Elkies28.K28Z008.datum534.exponent
    Elkies28.K28Z008.datum532.root Elkies28.K28Z008.datum533.root Elkies28.K28Z008.datum534.root
    55949 55950 55951
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum532 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum532 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum532 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum532 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum532 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55949, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum533 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum533 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum533 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum533 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum533 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55950, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum534 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum534 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum534 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum534 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum534 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55951, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142960) =
      [(55949, 2), (55950, 2), (55951, 2)])

/-- Fully split scalar CSR row 142961, above 694381. -/
theorem row_142961 : ordinaryPi (FullData.A.row (142961 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 694381) := ⟨Elkies28.K28Z008.datum535.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142961 : Fin 149155) 694381
    Elkies28.K28Z008.datum535.translatedRoot Elkies28.K28Z008.datum536.translatedRoot Elkies28.K28Z008.datum537.translatedRoot
    Elkies28.K28Z008.datum535.exponent Elkies28.K28Z008.datum536.exponent Elkies28.K28Z008.datum537.exponent
    Elkies28.K28Z008.datum535.root Elkies28.K28Z008.datum536.root Elkies28.K28Z008.datum537.root
    55952 55953 55954
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum535 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum535 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum535 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum535 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum535 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55952, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum536 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum536 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum536 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum536 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum536 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55953, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum537 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum537 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum537 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum537 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum537 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55954, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142961) =
      [(55952, 2), (55953, 2), (55954, 2)])

/-- Fully split scalar CSR row 142962, above 694483. -/
theorem row_142962 : ordinaryPi (FullData.A.row (142962 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 694483) := ⟨Elkies28.K28Z008.datum543.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142962 : Fin 149155) 694483
    Elkies28.K28Z008.datum543.translatedRoot Elkies28.K28Z008.datum544.translatedRoot Elkies28.K28Z008.datum545.translatedRoot
    Elkies28.K28Z008.datum543.exponent Elkies28.K28Z008.datum544.exponent Elkies28.K28Z008.datum545.exponent
    Elkies28.K28Z008.datum543.root Elkies28.K28Z008.datum544.root Elkies28.K28Z008.datum545.root
    55960 55961 55962
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum543 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum543 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum543 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum543 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum543 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55960, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum544 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum544 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum544 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum544 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum544 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55961, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum545 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum545 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum545 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum545 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum545 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55962, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142962) =
      [(55960, 2), (55961, 2), (55962, 2)])

/-- Fully split scalar CSR row 142963, above 694487. -/
theorem row_142963 : ordinaryPi (FullData.A.row (142963 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 694487) := ⟨Elkies28.K28Z008.datum546.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142963 : Fin 149155) 694487
    Elkies28.K28Z008.datum546.translatedRoot Elkies28.K28Z008.datum547.translatedRoot Elkies28.K28Z008.datum548.translatedRoot
    Elkies28.K28Z008.datum546.exponent Elkies28.K28Z008.datum547.exponent Elkies28.K28Z008.datum548.exponent
    Elkies28.K28Z008.datum546.root Elkies28.K28Z008.datum547.root Elkies28.K28Z008.datum548.root
    55963 55964 55965
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum546 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum546 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum546 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum546 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum546 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55963, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum547 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum547 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum547 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum547 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum547 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55964, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum548 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum548 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum548 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum548 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum548 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55965, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142963) =
      [(55963, 2), (55964, 2), (55965, 2)])

/-- Fully split scalar CSR row 142964, above 694511. -/
theorem row_142964 : ordinaryPi (FullData.A.row (142964 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 694511) := ⟨Elkies28.K28Z008.datum549.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142964 : Fin 149155) 694511
    Elkies28.K28Z008.datum549.translatedRoot Elkies28.K28Z008.datum550.translatedRoot Elkies28.K28Z008.datum551.translatedRoot
    Elkies28.K28Z008.datum549.exponent Elkies28.K28Z008.datum550.exponent Elkies28.K28Z008.datum551.exponent
    Elkies28.K28Z008.datum549.root Elkies28.K28Z008.datum550.root Elkies28.K28Z008.datum551.root
    55966 55967 55968
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum549 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum549 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum549 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum549 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum549 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55966, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum550 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum550 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum550 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum550 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum550 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55967, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum551 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum551 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum551 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum551 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum551 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55968, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142964) =
      [(55966, 2), (55967, 2), (55968, 2)])

/-- Fully split scalar CSR row 142965, above 694567. -/
theorem row_142965 : ordinaryPi (FullData.A.row (142965 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 694567) := ⟨Elkies28.K28Z008.datum555.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142965 : Fin 149155) 694567
    Elkies28.K28Z008.datum555.translatedRoot Elkies28.K28Z008.datum556.translatedRoot Elkies28.K28Z008.datum557.translatedRoot
    Elkies28.K28Z008.datum555.exponent Elkies28.K28Z008.datum556.exponent Elkies28.K28Z008.datum557.exponent
    Elkies28.K28Z008.datum555.root Elkies28.K28Z008.datum556.root Elkies28.K28Z008.datum557.root
    55972 55973 55974
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum555 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum555 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum555 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum555 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum555 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55972, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum556 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum556 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum556 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum556 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum556 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55973, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum557 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum557 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum557 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum557 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum557 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55974, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142965) =
      [(55972, 2), (55973, 2), (55974, 2)])

/-- Fully split scalar CSR row 142966, above 694609. -/
theorem row_142966 : ordinaryPi (FullData.A.row (142966 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 694609) := ⟨Elkies28.K28Z008.datum561.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142966 : Fin 149155) 694609
    Elkies28.K28Z008.datum561.translatedRoot Elkies28.K28Z008.datum562.translatedRoot Elkies28.K28Z008.datum563.translatedRoot
    Elkies28.K28Z008.datum561.exponent Elkies28.K28Z008.datum562.exponent Elkies28.K28Z008.datum563.exponent
    Elkies28.K28Z008.datum561.root Elkies28.K28Z008.datum562.root Elkies28.K28Z008.datum563.root
    55978 55979 55980
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum561 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum561 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum561 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum561 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum561 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55978, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum562 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum562 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum562 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum562 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum562 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55979, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum563 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum563 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum563 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum563 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum563 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55980, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142966) =
      [(55978, 2), (55979, 2), (55980, 2)])

/-- Fully split scalar CSR row 142967, above 694829. -/
theorem row_142967 : ordinaryPi (FullData.A.row (142967 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 694829) := ⟨Elkies28.K28Z008.datum574.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142967 : Fin 149155) 694829
    Elkies28.K28Z008.datum574.translatedRoot Elkies28.K28Z008.datum575.translatedRoot Elkies28.K28Z008.datum576.translatedRoot
    Elkies28.K28Z008.datum574.exponent Elkies28.K28Z008.datum575.exponent Elkies28.K28Z008.datum576.exponent
    Elkies28.K28Z008.datum574.root Elkies28.K28Z008.datum575.root Elkies28.K28Z008.datum576.root
    55991 55992 55993
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum574 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum574 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum574 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum574 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum574 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55991, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum575 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum575 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum575 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum575 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum575 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55992, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum576 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum576 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum576 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum576 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum576 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55993, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142967) =
      [(55991, 2), (55992, 2), (55993, 2)])

/-- Fully split scalar CSR row 142968, above 694867. -/
theorem row_142968 : ordinaryPi (FullData.A.row (142968 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 694867) := ⟨Elkies28.K28Z008.datum578.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142968 : Fin 149155) 694867
    Elkies28.K28Z008.datum578.translatedRoot Elkies28.K28Z008.datum579.translatedRoot Elkies28.K28Z008.datum580.translatedRoot
    Elkies28.K28Z008.datum578.exponent Elkies28.K28Z008.datum579.exponent Elkies28.K28Z008.datum580.exponent
    Elkies28.K28Z008.datum578.root Elkies28.K28Z008.datum579.root Elkies28.K28Z008.datum580.root
    55995 55996 55997
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum578 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum578 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum578 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum578 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum578 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55995, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum579 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum579 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum579 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum579 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum579 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55996, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum580 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum580 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum580 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum580 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum580 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55997, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142968) =
      [(55995, 2), (55996, 2), (55997, 2)])

/-- Fully split scalar CSR row 142969, above 694997. -/
theorem row_142969 : ordinaryPi (FullData.A.row (142969 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 694997) := ⟨Elkies28.K28Z008.datum585.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142969 : Fin 149155) 694997
    Elkies28.K28Z008.datum585.translatedRoot Elkies28.K28Z008.datum586.translatedRoot Elkies28.K28Z008.datum587.translatedRoot
    Elkies28.K28Z008.datum585.exponent Elkies28.K28Z008.datum586.exponent Elkies28.K28Z008.datum587.exponent
    Elkies28.K28Z008.datum585.root Elkies28.K28Z008.datum586.root Elkies28.K28Z008.datum587.root
    56002 56003 56004
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum585 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum585 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum585 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum585 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum585 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56002, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum586 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum586 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum586 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum586 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum586 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56003, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum587 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum587 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum587 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum587 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum587 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56004, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142969) =
      [(56002, 2), (56003, 2), (56004, 2)])

/-- Fully split scalar CSR row 142970, above 695069. -/
theorem row_142970 : ordinaryPi (FullData.A.row (142970 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 695069) := ⟨Elkies28.K28Z008.datum593.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142970 : Fin 149155) 695069
    Elkies28.K28Z008.datum593.translatedRoot Elkies28.K28Z008.datum594.translatedRoot Elkies28.K28Z008.datum595.translatedRoot
    Elkies28.K28Z008.datum593.exponent Elkies28.K28Z008.datum594.exponent Elkies28.K28Z008.datum595.exponent
    Elkies28.K28Z008.datum593.root Elkies28.K28Z008.datum594.root Elkies28.K28Z008.datum595.root
    56010 56011 56012
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum593 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum593 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum593 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum593 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum593 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56010, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum594 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum594 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum594 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum594 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum594 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56011, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum595 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum595 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum595 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum595 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum595 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56012, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142970) =
      [(56010, 2), (56011, 2), (56012, 2)])

/-- Fully split scalar CSR row 142971, above 695087. -/
theorem row_142971 : ordinaryPi (FullData.A.row (142971 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 695087) := ⟨Elkies28.K28Z008.datum597.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142971 : Fin 149155) 695087
    Elkies28.K28Z008.datum597.translatedRoot Elkies28.K28Z008.datum598.translatedRoot Elkies28.K28Z008.datum599.translatedRoot
    Elkies28.K28Z008.datum597.exponent Elkies28.K28Z008.datum598.exponent Elkies28.K28Z008.datum599.exponent
    Elkies28.K28Z008.datum597.root Elkies28.K28Z008.datum598.root Elkies28.K28Z008.datum599.root
    56014 56015 56016
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum597 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum597 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum597 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum597 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum597 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56014, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum598 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum598 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum598 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum598 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum598 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56015, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum599 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum599 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum599 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum599 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum599 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56016, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142971) =
      [(56014, 2), (56015, 2), (56016, 2)])

/-- Fully split scalar CSR row 142972, above 695111. -/
theorem row_142972 : ordinaryPi (FullData.A.row (142972 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 695111) := ⟨Elkies28.K28Z008.datum601.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142972 : Fin 149155) 695111
    Elkies28.K28Z008.datum601.translatedRoot Elkies28.K28Z008.datum602.translatedRoot Elkies28.K28Z008.datum603.translatedRoot
    Elkies28.K28Z008.datum601.exponent Elkies28.K28Z008.datum602.exponent Elkies28.K28Z008.datum603.exponent
    Elkies28.K28Z008.datum601.root Elkies28.K28Z008.datum602.root Elkies28.K28Z008.datum603.root
    56018 56019 56020
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum601 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum601 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum601 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum601 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum601 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56018, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum602 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum602 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum602 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum602 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum602 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56019, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum603 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum603 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum603 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum603 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum603 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56020, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142972) =
      [(56018, 2), (56019, 2), (56020, 2)])

/-- Fully split scalar CSR row 142973, above 695131. -/
theorem row_142973 : ordinaryPi (FullData.A.row (142973 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 695131) := ⟨Elkies28.K28Z008.datum604.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142973 : Fin 149155) 695131
    Elkies28.K28Z008.datum604.translatedRoot Elkies28.K28Z008.datum605.translatedRoot Elkies28.K28Z008.datum606.translatedRoot
    Elkies28.K28Z008.datum604.exponent Elkies28.K28Z008.datum605.exponent Elkies28.K28Z008.datum606.exponent
    Elkies28.K28Z008.datum604.root Elkies28.K28Z008.datum605.root Elkies28.K28Z008.datum606.root
    56021 56022 56023
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum604 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum604 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum604 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum604 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum604 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56021, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum605 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum605 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum605 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum605 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum605 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56022, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum606 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum606 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum606 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum606 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum606 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56023, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142973) =
      [(56021, 2), (56022, 2), (56023, 2)])

/-- Fully split scalar CSR row 142974, above 695369. -/
theorem row_142974 : ordinaryPi (FullData.A.row (142974 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 695369) := ⟨Elkies28.K28Z008.datum619.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142974 : Fin 149155) 695369
    Elkies28.K28Z008.datum619.translatedRoot Elkies28.K28Z008.datum620.translatedRoot Elkies28.K28Z008.datum621.translatedRoot
    Elkies28.K28Z008.datum619.exponent Elkies28.K28Z008.datum620.exponent Elkies28.K28Z008.datum621.exponent
    Elkies28.K28Z008.datum619.root Elkies28.K28Z008.datum620.root Elkies28.K28Z008.datum621.root
    56036 56037 56038
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum619 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum619 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum619 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum619 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum619 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56036, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum620 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum620 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum620 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum620 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum620 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56037, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum621 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum621 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum621 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum621 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum621 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56038, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142974) =
      [(56036, 2), (56037, 2), (56038, 2)])

/-- Fully split scalar CSR row 142975, above 695389. -/
theorem row_142975 : ordinaryPi (FullData.A.row (142975 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 695389) := ⟨Elkies28.K28Z008.datum624.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142975 : Fin 149155) 695389
    Elkies28.K28Z008.datum624.translatedRoot Elkies28.K28Z008.datum625.translatedRoot Elkies28.K28Z008.datum626.translatedRoot
    Elkies28.K28Z008.datum624.exponent Elkies28.K28Z008.datum625.exponent Elkies28.K28Z008.datum626.exponent
    Elkies28.K28Z008.datum624.root Elkies28.K28Z008.datum625.root Elkies28.K28Z008.datum626.root
    56041 56042 56043
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum624 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum624 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum624 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum624 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum624 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56041, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum625 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum625 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum625 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum625 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum625 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56042, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum626 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum626 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum626 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum626 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum626 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56043, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142975) =
      [(56041, 2), (56042, 2), (56043, 2)])

/-- Fully split scalar CSR row 142976, above 695447. -/
theorem row_142976 : ordinaryPi (FullData.A.row (142976 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 695447) := ⟨Elkies28.K28Z008.datum630.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142976 : Fin 149155) 695447
    Elkies28.K28Z008.datum630.translatedRoot Elkies28.K28Z008.datum631.translatedRoot Elkies28.K28Z008.datum632.translatedRoot
    Elkies28.K28Z008.datum630.exponent Elkies28.K28Z008.datum631.exponent Elkies28.K28Z008.datum632.exponent
    Elkies28.K28Z008.datum630.root Elkies28.K28Z008.datum631.root Elkies28.K28Z008.datum632.root
    56047 56048 56049
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum630 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum630 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum630 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum630 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum630 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56047, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum631 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum631 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum631 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum631 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum631 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56048, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum632 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum632 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum632 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum632 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum632 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56049, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142976) =
      [(56047, 2), (56048, 2), (56049, 2)])

/-- Fully split scalar CSR row 142977, above 695573. -/
theorem row_142977 : ordinaryPi (FullData.A.row (142977 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 695573) := ⟨Elkies28.K28Z008.datum635.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142977 : Fin 149155) 695573
    Elkies28.K28Z008.datum635.translatedRoot Elkies28.K28Z008.datum636.translatedRoot Elkies28.K28Z008.datum637.translatedRoot
    Elkies28.K28Z008.datum635.exponent Elkies28.K28Z008.datum636.exponent Elkies28.K28Z008.datum637.exponent
    Elkies28.K28Z008.datum635.root Elkies28.K28Z008.datum636.root Elkies28.K28Z008.datum637.root
    56052 56053 56054
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum635 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum635 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum635 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum635 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum635 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56052, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum636 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum636 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum636 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum636 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum636 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56053, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum637 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum637 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum637 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum637 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum637 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56054, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142977) =
      [(56052, 2), (56053, 2), (56054, 2)])

/-- Fully split scalar CSR row 142978, above 695593. -/
theorem row_142978 : ordinaryPi (FullData.A.row (142978 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 695593) := ⟨Elkies28.K28Z008.datum638.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142978 : Fin 149155) 695593
    Elkies28.K28Z008.datum638.translatedRoot Elkies28.K28Z008.datum639.translatedRoot Elkies28.K28Z008.datum640.translatedRoot
    Elkies28.K28Z008.datum638.exponent Elkies28.K28Z008.datum639.exponent Elkies28.K28Z008.datum640.exponent
    Elkies28.K28Z008.datum638.root Elkies28.K28Z008.datum639.root Elkies28.K28Z008.datum640.root
    56055 56056 56057
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum638 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum638 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum638 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum638 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum638 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56055, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum639 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum639 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum639 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum639 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum639 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56056, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum640 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum640 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum640 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum640 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum640 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56057, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142978) =
      [(56055, 2), (56056, 2), (56057, 2)])

/-- Fully split scalar CSR row 142979, above 695663. -/
theorem row_142979 : ordinaryPi (FullData.A.row (142979 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 695663) := ⟨Elkies28.K28Z008.datum646.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142979 : Fin 149155) 695663
    Elkies28.K28Z008.datum646.translatedRoot Elkies28.K28Z008.datum647.translatedRoot Elkies28.K28Z008.datum648.translatedRoot
    Elkies28.K28Z008.datum646.exponent Elkies28.K28Z008.datum647.exponent Elkies28.K28Z008.datum648.exponent
    Elkies28.K28Z008.datum646.root Elkies28.K28Z008.datum647.root Elkies28.K28Z008.datum648.root
    56063 56064 56065
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum646 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum646 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum646 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum646 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum646 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56063, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum647 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum647 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum647 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum647 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum647 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56064, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum648 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum648 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum648 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum648 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum648 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56065, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142979) =
      [(56063, 2), (56064, 2), (56065, 2)])

/-- Fully split scalar CSR row 142980, above 696083. -/
theorem row_142980 : ordinaryPi (FullData.A.row (142980 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 696083) := ⟨Elkies28.K28Z008.datum665.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142980 : Fin 149155) 696083
    Elkies28.K28Z008.datum665.translatedRoot Elkies28.K28Z008.datum666.translatedRoot Elkies28.K28Z008.datum667.translatedRoot
    Elkies28.K28Z008.datum665.exponent Elkies28.K28Z008.datum666.exponent Elkies28.K28Z008.datum667.exponent
    Elkies28.K28Z008.datum665.root Elkies28.K28Z008.datum666.root Elkies28.K28Z008.datum667.root
    56082 56083 56084
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum665 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum665 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum665 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum665 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum665 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56082, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum666 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum666 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum666 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum666 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum666 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56083, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum667 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum667 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum667 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum667 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum667 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56084, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142980) =
      [(56082, 2), (56083, 2), (56084, 2)])

/-- Fully split scalar CSR row 142981, above 696181. -/
theorem row_142981 : ordinaryPi (FullData.A.row (142981 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 696181) := ⟨Elkies28.K28Z008.datum670.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142981 : Fin 149155) 696181
    Elkies28.K28Z008.datum670.translatedRoot Elkies28.K28Z008.datum671.translatedRoot Elkies28.K28Z008.datum672.translatedRoot
    Elkies28.K28Z008.datum670.exponent Elkies28.K28Z008.datum671.exponent Elkies28.K28Z008.datum672.exponent
    Elkies28.K28Z008.datum670.root Elkies28.K28Z008.datum671.root Elkies28.K28Z008.datum672.root
    56087 56088 56089
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum670 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum670 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum670 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum670 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum670 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56087, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum671 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum671 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum671 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum671 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum671 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56088, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum672 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum672 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum672 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum672 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum672 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56089, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142981) =
      [(56087, 2), (56088, 2), (56089, 2)])

/-- Fully split scalar CSR row 142982, above 696271. -/
theorem row_142982 : ordinaryPi (FullData.A.row (142982 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 696271) := ⟨Elkies28.K28Z008.datum674.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142982 : Fin 149155) 696271
    Elkies28.K28Z008.datum674.translatedRoot Elkies28.K28Z008.datum675.translatedRoot Elkies28.K28Z008.datum676.translatedRoot
    Elkies28.K28Z008.datum674.exponent Elkies28.K28Z008.datum675.exponent Elkies28.K28Z008.datum676.exponent
    Elkies28.K28Z008.datum674.root Elkies28.K28Z008.datum675.root Elkies28.K28Z008.datum676.root
    56091 56092 56093
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum674 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum674 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum674 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum674 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum674 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum675 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum675 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum675 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum675 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum675 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56092, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum676 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum676 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum676 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum676 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum676 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56093, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142982) =
      [(56091, 2), (56092, 2), (56093, 2)])

/-- Fully split scalar CSR row 142983, above 696317. -/
theorem row_142983 : ordinaryPi (FullData.A.row (142983 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 696317) := ⟨Elkies28.K28Z008.datum677.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142983 : Fin 149155) 696317
    Elkies28.K28Z008.datum677.translatedRoot Elkies28.K28Z008.datum678.translatedRoot Elkies28.K28Z008.datum679.translatedRoot
    Elkies28.K28Z008.datum677.exponent Elkies28.K28Z008.datum678.exponent Elkies28.K28Z008.datum679.exponent
    Elkies28.K28Z008.datum677.root Elkies28.K28Z008.datum678.root Elkies28.K28Z008.datum679.root
    56094 56095 56096
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum677 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum677 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum677 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum677 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum677 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56094, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum678 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum678 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum678 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum678 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum678 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56095, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum679 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum679 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum679 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum679 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum679 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56096, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142983) =
      [(56094, 2), (56095, 2), (56096, 2)])

/-- Fully split scalar CSR row 142984, above 696361. -/
theorem row_142984 : ordinaryPi (FullData.A.row (142984 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 696361) := ⟨Elkies28.K28Z008.datum682.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142984 : Fin 149155) 696361
    Elkies28.K28Z008.datum682.translatedRoot Elkies28.K28Z008.datum683.translatedRoot Elkies28.K28Z008.datum684.translatedRoot
    Elkies28.K28Z008.datum682.exponent Elkies28.K28Z008.datum683.exponent Elkies28.K28Z008.datum684.exponent
    Elkies28.K28Z008.datum682.root Elkies28.K28Z008.datum683.root Elkies28.K28Z008.datum684.root
    56099 56100 56101
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum682 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum682 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum682 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum682 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum682 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56099, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum683 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum683 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum683 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum683 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum683 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56100, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum684 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum684 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum684 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum684 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum684 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56101, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142984) =
      [(56099, 2), (56100, 2), (56101, 2)])

/-- Fully split scalar CSR row 142985, above 696403. -/
theorem row_142985 : ordinaryPi (FullData.A.row (142985 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 696403) := ⟨Elkies28.K28Z008.datum685.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142985 : Fin 149155) 696403
    Elkies28.K28Z008.datum685.translatedRoot Elkies28.K28Z008.datum686.translatedRoot Elkies28.K28Z008.datum687.translatedRoot
    Elkies28.K28Z008.datum685.exponent Elkies28.K28Z008.datum686.exponent Elkies28.K28Z008.datum687.exponent
    Elkies28.K28Z008.datum685.root Elkies28.K28Z008.datum686.root Elkies28.K28Z008.datum687.root
    56102 56103 56104
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum685 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum685 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum685 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum685 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum685 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum686 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum686 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum686 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum686 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum686 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56103, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum687 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum687 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum687 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum687 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum687 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56104, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142985) =
      [(56102, 2), (56103, 2), (56104, 2)])

/-- Fully split scalar CSR row 142986, above 696517. -/
theorem row_142986 : ordinaryPi (FullData.A.row (142986 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 696517) := ⟨Elkies28.K28Z008.datum693.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142986 : Fin 149155) 696517
    Elkies28.K28Z008.datum693.translatedRoot Elkies28.K28Z008.datum694.translatedRoot Elkies28.K28Z008.datum695.translatedRoot
    Elkies28.K28Z008.datum693.exponent Elkies28.K28Z008.datum694.exponent Elkies28.K28Z008.datum695.exponent
    Elkies28.K28Z008.datum693.root Elkies28.K28Z008.datum694.root Elkies28.K28Z008.datum695.root
    56110 56111 56112
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum693 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum693 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum693 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum693 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum693 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum694 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum694 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum694 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum694 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum694 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56111, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum695 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum695 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum695 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum695 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum695 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56112, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142986) =
      [(56110, 2), (56111, 2), (56112, 2)])

/-- Fully split scalar CSR row 142987, above 696569. -/
theorem row_142987 : ordinaryPi (FullData.A.row (142987 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 696569) := ⟨Elkies28.K28Z008.datum697.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142987 : Fin 149155) 696569
    Elkies28.K28Z008.datum697.translatedRoot Elkies28.K28Z008.datum698.translatedRoot Elkies28.K28Z008.datum699.translatedRoot
    Elkies28.K28Z008.datum697.exponent Elkies28.K28Z008.datum698.exponent Elkies28.K28Z008.datum699.exponent
    Elkies28.K28Z008.datum697.root Elkies28.K28Z008.datum698.root Elkies28.K28Z008.datum699.root
    56114 56115 56116
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum697 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum697 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum697 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum697 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum697 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56114, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum698 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum698 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum698 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum698 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum698 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56115, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum699 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum699 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum699 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum699 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum699 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56116, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142987) =
      [(56114, 2), (56115, 2), (56116, 2)])

/-- Fully split scalar CSR row 142988, above 696809. -/
theorem row_142988 : ordinaryPi (FullData.A.row (142988 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 696809) := ⟨Elkies28.K28Z008.datum709.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142988 : Fin 149155) 696809
    Elkies28.K28Z008.datum709.translatedRoot Elkies28.K28Z008.datum710.translatedRoot Elkies28.K28Z008.datum711.translatedRoot
    Elkies28.K28Z008.datum709.exponent Elkies28.K28Z008.datum710.exponent Elkies28.K28Z008.datum711.exponent
    Elkies28.K28Z008.datum709.root Elkies28.K28Z008.datum710.root Elkies28.K28Z008.datum711.root
    56126 56127 56128
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum709 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum709 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum709 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum709 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum709 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56126, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum710 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum710 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum710 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum710 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum710 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56127, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum711 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum711 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum711 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum711 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum711 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56128, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142988) =
      [(56126, 2), (56127, 2), (56128, 2)])

/-- Fully split scalar CSR row 142989, above 696811. -/
theorem row_142989 : ordinaryPi (FullData.A.row (142989 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 696811) := ⟨Elkies28.K28Z008.datum712.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142989 : Fin 149155) 696811
    Elkies28.K28Z008.datum712.translatedRoot Elkies28.K28Z008.datum713.translatedRoot Elkies28.K28Z008.datum714.translatedRoot
    Elkies28.K28Z008.datum712.exponent Elkies28.K28Z008.datum713.exponent Elkies28.K28Z008.datum714.exponent
    Elkies28.K28Z008.datum712.root Elkies28.K28Z008.datum713.root Elkies28.K28Z008.datum714.root
    56129 56130 56131
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum712 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum712 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum712 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum712 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum712 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56129, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum713 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum713 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum713 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum713 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum713 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56130, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum714 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum714 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum714 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum714 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum714 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56131, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142989) =
      [(56129, 2), (56130, 2), (56131, 2)])

/-- Fully split scalar CSR row 142990, above 696833. -/
theorem row_142990 : ordinaryPi (FullData.A.row (142990 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 696833) := ⟨Elkies28.K28Z008.datum716.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142990 : Fin 149155) 696833
    Elkies28.K28Z008.datum716.translatedRoot Elkies28.K28Z008.datum717.translatedRoot Elkies28.K28Z008.datum718.translatedRoot
    Elkies28.K28Z008.datum716.exponent Elkies28.K28Z008.datum717.exponent Elkies28.K28Z008.datum718.exponent
    Elkies28.K28Z008.datum716.root Elkies28.K28Z008.datum717.root Elkies28.K28Z008.datum718.root
    56133 56134 56135
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum716 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum716 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum716 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum716 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum716 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56133, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum717 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum717 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum717 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum717 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum717 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56134, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum718 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum718 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum718 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum718 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum718 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56135, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142990) =
      [(56133, 2), (56134, 2), (56135, 2)])

/-- Fully split scalar CSR row 142991, above 696853. -/
theorem row_142991 : ordinaryPi (FullData.A.row (142991 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 696853) := ⟨Elkies28.K28Z008.datum720.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142991 : Fin 149155) 696853
    Elkies28.K28Z008.datum720.translatedRoot Elkies28.K28Z008.datum721.translatedRoot Elkies28.K28Z008.datum722.translatedRoot
    Elkies28.K28Z008.datum720.exponent Elkies28.K28Z008.datum721.exponent Elkies28.K28Z008.datum722.exponent
    Elkies28.K28Z008.datum720.root Elkies28.K28Z008.datum721.root Elkies28.K28Z008.datum722.root
    56137 56138 56139
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum720 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum720 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum720 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum720 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum720 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56137, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum721 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum721 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum721 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum721 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum721 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56138, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum722 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum722 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum722 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum722 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum722 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56139, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142991) =
      [(56137, 2), (56138, 2), (56139, 2)])

/-- Fully split scalar CSR row 142992, above 696937. -/
theorem row_142992 : ordinaryPi (FullData.A.row (142992 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 696937) := ⟨Elkies28.K28Z008.datum726.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142992 : Fin 149155) 696937
    Elkies28.K28Z008.datum726.translatedRoot Elkies28.K28Z008.datum727.translatedRoot Elkies28.K28Z008.datum728.translatedRoot
    Elkies28.K28Z008.datum726.exponent Elkies28.K28Z008.datum727.exponent Elkies28.K28Z008.datum728.exponent
    Elkies28.K28Z008.datum726.root Elkies28.K28Z008.datum727.root Elkies28.K28Z008.datum728.root
    56143 56144 56145
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum726 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum726 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum726 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum726 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum726 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56143, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum727 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum727 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum727 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum727 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum727 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56144, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum728 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum728 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum728 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum728 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum728 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56145, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142992) =
      [(56143, 2), (56144, 2), (56145, 2)])

/-- Fully split scalar CSR row 142993, above 696961. -/
theorem row_142993 : ordinaryPi (FullData.A.row (142993 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 696961) := ⟨Elkies28.K28Z008.datum729.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142993 : Fin 149155) 696961
    Elkies28.K28Z008.datum729.translatedRoot Elkies28.K28Z008.datum730.translatedRoot Elkies28.K28Z008.datum731.translatedRoot
    Elkies28.K28Z008.datum729.exponent Elkies28.K28Z008.datum730.exponent Elkies28.K28Z008.datum731.exponent
    Elkies28.K28Z008.datum729.root Elkies28.K28Z008.datum730.root Elkies28.K28Z008.datum731.root
    56146 56147 56148
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum729 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum729 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum729 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum729 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum729 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56146, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum730 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum730 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum730 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum730 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum730 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56147, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum731 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum731 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum731 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum731 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum731 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56148, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142993) =
      [(56146, 2), (56147, 2), (56148, 2)])

/-- Fully split scalar CSR row 142994, above 697033. -/
theorem row_142994 : ordinaryPi (FullData.A.row (142994 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 697033) := ⟨Elkies28.K28Z008.datum736.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142994 : Fin 149155) 697033
    Elkies28.K28Z008.datum736.translatedRoot Elkies28.K28Z008.datum737.translatedRoot Elkies28.K28Z008.datum738.translatedRoot
    Elkies28.K28Z008.datum736.exponent Elkies28.K28Z008.datum737.exponent Elkies28.K28Z008.datum738.exponent
    Elkies28.K28Z008.datum736.root Elkies28.K28Z008.datum737.root Elkies28.K28Z008.datum738.root
    56153 56154 56155
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum736 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum736 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum736 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum736 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum736 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56153, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum737 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum737 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum737 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum737 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum737 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56154, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum738 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum738 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum738 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum738 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum738 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56155, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142994) =
      [(56153, 2), (56154, 2), (56155, 2)])

/-- Fully split scalar CSR row 142995, above 697069. -/
theorem row_142995 : ordinaryPi (FullData.A.row (142995 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 697069) := ⟨Elkies28.K28Z008.datum741.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142995 : Fin 149155) 697069
    Elkies28.K28Z008.datum741.translatedRoot Elkies28.K28Z008.datum742.translatedRoot Elkies28.K28Z008.datum743.translatedRoot
    Elkies28.K28Z008.datum741.exponent Elkies28.K28Z008.datum742.exponent Elkies28.K28Z008.datum743.exponent
    Elkies28.K28Z008.datum741.root Elkies28.K28Z008.datum742.root Elkies28.K28Z008.datum743.root
    56158 56159 56160
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum741 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum741 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum741 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum741 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum741 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56158, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum742 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum742 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum742 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum742 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum742 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56159, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum743 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum743 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum743 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum743 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum743 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56160, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142995) =
      [(56158, 2), (56159, 2), (56160, 2)])

/-- Fully split scalar CSR row 142996, above 697093. -/
theorem row_142996 : ordinaryPi (FullData.A.row (142996 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 697093) := ⟨Elkies28.K28Z008.datum746.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142996 : Fin 149155) 697093
    Elkies28.K28Z008.datum746.translatedRoot Elkies28.K28Z008.datum747.translatedRoot Elkies28.K28Z008.datum748.translatedRoot
    Elkies28.K28Z008.datum746.exponent Elkies28.K28Z008.datum747.exponent Elkies28.K28Z008.datum748.exponent
    Elkies28.K28Z008.datum746.root Elkies28.K28Z008.datum747.root Elkies28.K28Z008.datum748.root
    56163 56164 56165
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum746 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum746 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum746 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum746 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum746 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56163, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum747 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum747 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum747 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum747 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum747 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56164, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum748 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum748 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum748 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum748 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum748 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56165, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142996) =
      [(56163, 2), (56164, 2), (56165, 2)])

/-- Fully split scalar CSR row 142997, above 697111. -/
theorem row_142997 : ordinaryPi (FullData.A.row (142997 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 697111) := ⟨Elkies28.K28Z008.datum749.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142997 : Fin 149155) 697111
    Elkies28.K28Z008.datum749.translatedRoot Elkies28.K28Z008.datum750.translatedRoot Elkies28.K28Z008.datum751.translatedRoot
    Elkies28.K28Z008.datum749.exponent Elkies28.K28Z008.datum750.exponent Elkies28.K28Z008.datum751.exponent
    Elkies28.K28Z008.datum749.root Elkies28.K28Z008.datum750.root Elkies28.K28Z008.datum751.root
    56166 56167 56168
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum749 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum749 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum749 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum749 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum749 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56166, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum750 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum750 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum750 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum750 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum750 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56167, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum751 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum751 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum751 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum751 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum751 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56168, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142997) =
      [(56166, 2), (56167, 2), (56168, 2)])

/-- Fully split scalar CSR row 142998, above 697441. -/
theorem row_142998 : ordinaryPi (FullData.A.row (142998 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 697441) := ⟨Elkies28.K28Z008.datum764.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142998 : Fin 149155) 697441
    Elkies28.K28Z008.datum764.translatedRoot Elkies28.K28Z008.datum765.translatedRoot Elkies28.K28Z008.datum766.translatedRoot
    Elkies28.K28Z008.datum764.exponent Elkies28.K28Z008.datum765.exponent Elkies28.K28Z008.datum766.exponent
    Elkies28.K28Z008.datum764.root Elkies28.K28Z008.datum765.root Elkies28.K28Z008.datum766.root
    56181 56182 56183
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum764 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum764 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum764 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum764 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum764 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56181, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum765 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum765 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum765 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum765 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum765 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56182, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum766 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum766 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum766 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum766 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum766 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56183, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142998) =
      [(56181, 2), (56182, 2), (56183, 2)])

/-- Fully split scalar CSR row 142999, above 697519. -/
theorem row_142999 : ordinaryPi (FullData.A.row (142999 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 697519) := ⟨Elkies28.K28Z008.datum772.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142999 : Fin 149155) 697519
    Elkies28.K28Z008.datum772.translatedRoot Elkies28.K28Z008.datum773.translatedRoot Elkies28.K28Z008.datum774.translatedRoot
    Elkies28.K28Z008.datum772.exponent Elkies28.K28Z008.datum773.exponent Elkies28.K28Z008.datum774.exponent
    Elkies28.K28Z008.datum772.root Elkies28.K28Z008.datum773.root Elkies28.K28Z008.datum774.root
    56189 56190 56191
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum772 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum772 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum772 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum772 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum772 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56189, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum773 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum773 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum773 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum773 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum773 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56190, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum774 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum774 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum774 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum774 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum774 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56191, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142999) =
      [(56189, 2), (56190, 2), (56191, 2)])

/-- Fully split scalar CSR row 143000, above 697601. -/
theorem row_143000 : ordinaryPi (FullData.A.row (143000 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 697601) := ⟨Elkies28.K28Z008.datum778.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143000 : Fin 149155) 697601
    Elkies28.K28Z008.datum778.translatedRoot Elkies28.K28Z008.datum779.translatedRoot Elkies28.K28Z008.datum780.translatedRoot
    Elkies28.K28Z008.datum778.exponent Elkies28.K28Z008.datum779.exponent Elkies28.K28Z008.datum780.exponent
    Elkies28.K28Z008.datum778.root Elkies28.K28Z008.datum779.root Elkies28.K28Z008.datum780.root
    56195 56196 56197
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum778 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum778 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum778 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum778 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum778 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56195, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum779 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum779 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum779 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum779 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum779 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum780 ∈ Elkies28.K28C280.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum780 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum780 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum780 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum780 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56197, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143000) =
      [(56195, 2), (56196, 2), (56197, 2)])

/-- Fully split scalar CSR row 143001, above 697681. -/
theorem row_143001 : ordinaryPi (FullData.A.row (143001 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 697681) := ⟨Elkies28.K28Z008.datum783.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143001 : Fin 149155) 697681
    Elkies28.K28Z008.datum783.translatedRoot Elkies28.K28Z008.datum784.translatedRoot Elkies28.K28Z008.datum785.translatedRoot
    Elkies28.K28Z008.datum783.exponent Elkies28.K28Z008.datum784.exponent Elkies28.K28Z008.datum785.exponent
    Elkies28.K28Z008.datum783.root Elkies28.K28Z008.datum784.root Elkies28.K28Z008.datum785.root
    56200 56201 56202
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum783 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum783 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum783 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum783 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum783 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56200, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum784 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum784 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum784 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum784 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum784 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56201, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum785 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum785 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum785 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum785 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum785 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56202, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143001) =
      [(56200, 2), (56201, 2), (56202, 2)])

/-- Fully split scalar CSR row 143002, above 697727. -/
theorem row_143002 : ordinaryPi (FullData.A.row (143002 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 697727) := ⟨Elkies28.K28Z008.datum787.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143002 : Fin 149155) 697727
    Elkies28.K28Z008.datum787.translatedRoot Elkies28.K28Z008.datum788.translatedRoot Elkies28.K28Z008.datum789.translatedRoot
    Elkies28.K28Z008.datum787.exponent Elkies28.K28Z008.datum788.exponent Elkies28.K28Z008.datum789.exponent
    Elkies28.K28Z008.datum787.root Elkies28.K28Z008.datum788.root Elkies28.K28Z008.datum789.root
    56204 56205 56206
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum787 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum787 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum787 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum787 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum787 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56204, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum788 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum788 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum788 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum788 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum788 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56205, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum789 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum789 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum789 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum789 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum789 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56206, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143002) =
      [(56204, 2), (56205, 2), (56206, 2)])

/-- Fully split scalar CSR row 143003, above 697937. -/
theorem row_143003 : ordinaryPi (FullData.A.row (143003 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 697937) := ⟨Elkies28.K28Z008.datum796.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143003 : Fin 149155) 697937
    Elkies28.K28Z008.datum796.translatedRoot Elkies28.K28Z008.datum797.translatedRoot Elkies28.K28Z008.datum798.translatedRoot
    Elkies28.K28Z008.datum796.exponent Elkies28.K28Z008.datum797.exponent Elkies28.K28Z008.datum798.exponent
    Elkies28.K28Z008.datum796.root Elkies28.K28Z008.datum797.root Elkies28.K28Z008.datum798.root
    56213 56214 56215
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum796 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum796 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum796 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum796 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum796 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56213, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum797 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum797 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum797 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum797 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum797 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum798 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum798 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum798 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum798 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum798 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56215, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143003) =
      [(56213, 2), (56214, 2), (56215, 2)])

/-- Fully split scalar CSR row 143004, above 697993. -/
theorem row_143004 : ordinaryPi (FullData.A.row (143004 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 697993) := ⟨Elkies28.K28Z008.datum801.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143004 : Fin 149155) 697993
    Elkies28.K28Z008.datum801.translatedRoot Elkies28.K28Z008.datum802.translatedRoot Elkies28.K28Z008.datum803.translatedRoot
    Elkies28.K28Z008.datum801.exponent Elkies28.K28Z008.datum802.exponent Elkies28.K28Z008.datum803.exponent
    Elkies28.K28Z008.datum801.root Elkies28.K28Z008.datum802.root Elkies28.K28Z008.datum803.root
    56218 56219 56220
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum801 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum801 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum801 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum801 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum801 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56218, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum802 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum802 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum802 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum802 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum802 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56219, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum803 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum803 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum803 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum803 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum803 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56220, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143004) =
      [(56218, 2), (56219, 2), (56220, 2)])

/-- Fully split scalar CSR row 143005, above 698183. -/
theorem row_143005 : ordinaryPi (FullData.A.row (143005 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 698183) := ⟨Elkies28.K28Z008.datum811.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143005 : Fin 149155) 698183
    Elkies28.K28Z008.datum811.translatedRoot Elkies28.K28Z008.datum812.translatedRoot Elkies28.K28Z008.datum813.translatedRoot
    Elkies28.K28Z008.datum811.exponent Elkies28.K28Z008.datum812.exponent Elkies28.K28Z008.datum813.exponent
    Elkies28.K28Z008.datum811.root Elkies28.K28Z008.datum812.root Elkies28.K28Z008.datum813.root
    56228 56229 56230
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum811 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum811 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum811 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum811 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum811 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56228, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum812 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum812 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum812 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum812 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum812 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56229, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum813 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum813 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum813 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum813 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum813 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56230, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143005) =
      [(56228, 2), (56229, 2), (56230, 2)])

/-- Fully split scalar CSR row 143006, above 698293. -/
theorem row_143006 : ordinaryPi (FullData.A.row (143006 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 698293) := ⟨Elkies28.K28Z008.datum820.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143006 : Fin 149155) 698293
    Elkies28.K28Z008.datum820.translatedRoot Elkies28.K28Z008.datum821.translatedRoot Elkies28.K28Z008.datum822.translatedRoot
    Elkies28.K28Z008.datum820.exponent Elkies28.K28Z008.datum821.exponent Elkies28.K28Z008.datum822.exponent
    Elkies28.K28Z008.datum820.root Elkies28.K28Z008.datum821.root Elkies28.K28Z008.datum822.root
    56237 56238 56239
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum820 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum820 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum820 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum820 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum820 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56237, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum821 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum821 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum821 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum821 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum821 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56238, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum822 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum822 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum822 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum822 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum822 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56239, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143006) =
      [(56237, 2), (56238, 2), (56239, 2)])

/-- Fully split scalar CSR row 143007, above 698413. -/
theorem row_143007 : ordinaryPi (FullData.A.row (143007 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 698413) := ⟨Elkies28.K28Z008.datum825.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143007 : Fin 149155) 698413
    Elkies28.K28Z008.datum825.translatedRoot Elkies28.K28Z008.datum826.translatedRoot Elkies28.K28Z008.datum827.translatedRoot
    Elkies28.K28Z008.datum825.exponent Elkies28.K28Z008.datum826.exponent Elkies28.K28Z008.datum827.exponent
    Elkies28.K28Z008.datum825.root Elkies28.K28Z008.datum826.root Elkies28.K28Z008.datum827.root
    56242 56243 56244
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum825 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum825 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum825 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum825 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum825 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56242, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum826 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum826 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum826 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum826 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum826 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56243, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum827 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum827 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum827 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum827 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum827 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56244, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143007) =
      [(56242, 2), (56243, 2), (56244, 2)])

/-- Fully split scalar CSR row 143008, above 698507. -/
theorem row_143008 : ordinaryPi (FullData.A.row (143008 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 698507) := ⟨Elkies28.K28Z008.datum833.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143008 : Fin 149155) 698507
    Elkies28.K28Z008.datum833.translatedRoot Elkies28.K28Z008.datum834.translatedRoot Elkies28.K28Z008.datum835.translatedRoot
    Elkies28.K28Z008.datum833.exponent Elkies28.K28Z008.datum834.exponent Elkies28.K28Z008.datum835.exponent
    Elkies28.K28Z008.datum833.root Elkies28.K28Z008.datum834.root Elkies28.K28Z008.datum835.root
    56250 56251 56252
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum833 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum833 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum833 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum833 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum833 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56250, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum834 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum834 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum834 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum834 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum834 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56251, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum835 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum835 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum835 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum835 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum835 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56252, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143008) =
      [(56250, 2), (56251, 2), (56252, 2)])

/-- Fully split scalar CSR row 143009, above 698521. -/
theorem row_143009 : ordinaryPi (FullData.A.row (143009 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 698521) := ⟨Elkies28.K28Z008.datum836.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143009 : Fin 149155) 698521
    Elkies28.K28Z008.datum836.translatedRoot Elkies28.K28Z008.datum837.translatedRoot Elkies28.K28Z008.datum838.translatedRoot
    Elkies28.K28Z008.datum836.exponent Elkies28.K28Z008.datum837.exponent Elkies28.K28Z008.datum838.exponent
    Elkies28.K28Z008.datum836.root Elkies28.K28Z008.datum837.root Elkies28.K28Z008.datum838.root
    56253 56254 56255
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum836 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum836 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum836 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum836 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum836 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56253, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum837 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum837 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum837 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum837 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum837 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56254, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum838 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum838 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum838 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum838 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum838 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56255, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143009) =
      [(56253, 2), (56254, 2), (56255, 2)])

/-- Fully split scalar CSR row 143010, above 698567. -/
theorem row_143010 : ordinaryPi (FullData.A.row (143010 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 698567) := ⟨Elkies28.K28Z008.datum841.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143010 : Fin 149155) 698567
    Elkies28.K28Z008.datum841.translatedRoot Elkies28.K28Z008.datum842.translatedRoot Elkies28.K28Z008.datum843.translatedRoot
    Elkies28.K28Z008.datum841.exponent Elkies28.K28Z008.datum842.exponent Elkies28.K28Z008.datum843.exponent
    Elkies28.K28Z008.datum841.root Elkies28.K28Z008.datum842.root Elkies28.K28Z008.datum843.root
    56258 56259 56260
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum841 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum841 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum841 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum841 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum841 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56258, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum842 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum842 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum842 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum842 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum842 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56259, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum843 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum843 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum843 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum843 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum843 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56260, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143010) =
      [(56258, 2), (56259, 2), (56260, 2)])

/-- Fully split scalar CSR row 143011, above 698653. -/
theorem row_143011 : ordinaryPi (FullData.A.row (143011 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 698653) := ⟨Elkies28.K28Z008.datum845.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143011 : Fin 149155) 698653
    Elkies28.K28Z008.datum845.translatedRoot Elkies28.K28Z008.datum846.translatedRoot Elkies28.K28Z008.datum847.translatedRoot
    Elkies28.K28Z008.datum845.exponent Elkies28.K28Z008.datum846.exponent Elkies28.K28Z008.datum847.exponent
    Elkies28.K28Z008.datum845.root Elkies28.K28Z008.datum846.root Elkies28.K28Z008.datum847.root
    56262 56263 56264
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum845 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum845 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum845 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum845 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum845 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56262, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum846 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum846 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum846 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum846 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum846 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56263, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum847 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum847 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum847 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum847 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum847 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56264, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143011) =
      [(56262, 2), (56263, 2), (56264, 2)])

/-- Fully split scalar CSR row 143012, above 698701. -/
theorem row_143012 : ordinaryPi (FullData.A.row (143012 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 698701) := ⟨Elkies28.K28Z008.datum848.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143012 : Fin 149155) 698701
    Elkies28.K28Z008.datum848.translatedRoot Elkies28.K28Z008.datum849.translatedRoot Elkies28.K28Z008.datum850.translatedRoot
    Elkies28.K28Z008.datum848.exponent Elkies28.K28Z008.datum849.exponent Elkies28.K28Z008.datum850.exponent
    Elkies28.K28Z008.datum848.root Elkies28.K28Z008.datum849.root Elkies28.K28Z008.datum850.root
    56265 56266 56267
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum848 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum848 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum848 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum848 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum848 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56265, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum849 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum849 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum849 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum849 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum849 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56266, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum850 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum850 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum850 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum850 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum850 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56267, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143012) =
      [(56265, 2), (56266, 2), (56267, 2)])

/-- Fully split scalar CSR row 143013, above 698821. -/
theorem row_143013 : ordinaryPi (FullData.A.row (143013 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 698821) := ⟨Elkies28.K28Z008.datum856.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143013 : Fin 149155) 698821
    Elkies28.K28Z008.datum856.translatedRoot Elkies28.K28Z008.datum857.translatedRoot Elkies28.K28Z008.datum858.translatedRoot
    Elkies28.K28Z008.datum856.exponent Elkies28.K28Z008.datum857.exponent Elkies28.K28Z008.datum858.exponent
    Elkies28.K28Z008.datum856.root Elkies28.K28Z008.datum857.root Elkies28.K28Z008.datum858.root
    56273 56274 56275
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum856 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum856 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum856 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum856 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum856 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56273, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum857 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum857 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum857 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum857 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum857 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56274, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum858 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum858 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum858 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum858 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum858 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56275, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143013) =
      [(56273, 2), (56274, 2), (56275, 2)])

/-- Fully split scalar CSR row 143014, above 698827. -/
theorem row_143014 : ordinaryPi (FullData.A.row (143014 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 698827) := ⟨Elkies28.K28Z008.datum859.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143014 : Fin 149155) 698827
    Elkies28.K28Z008.datum859.translatedRoot Elkies28.K28Z008.datum860.translatedRoot Elkies28.K28Z008.datum861.translatedRoot
    Elkies28.K28Z008.datum859.exponent Elkies28.K28Z008.datum860.exponent Elkies28.K28Z008.datum861.exponent
    Elkies28.K28Z008.datum859.root Elkies28.K28Z008.datum860.root Elkies28.K28Z008.datum861.root
    56276 56277 56278
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum859 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum859 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum859 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum859 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum859 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56276, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum860 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum860 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum860 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum860 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum860 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56277, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum861 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum861 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum861 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum861 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum861 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56278, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143014) =
      [(56276, 2), (56277, 2), (56278, 2)])

/-- Fully split scalar CSR row 143015, above 699001. -/
theorem row_143015 : ordinaryPi (FullData.A.row (143015 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 699001) := ⟨Elkies28.K28Z008.datum870.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143015 : Fin 149155) 699001
    Elkies28.K28Z008.datum870.translatedRoot Elkies28.K28Z008.datum871.translatedRoot Elkies28.K28Z008.datum872.translatedRoot
    Elkies28.K28Z008.datum870.exponent Elkies28.K28Z008.datum871.exponent Elkies28.K28Z008.datum872.exponent
    Elkies28.K28Z008.datum870.root Elkies28.K28Z008.datum871.root Elkies28.K28Z008.datum872.root
    56287 56288 56289
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum870 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum870 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum870 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum870 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum870 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56287, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum871 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum871 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum871 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum871 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum871 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56288, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum872 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum872 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum872 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum872 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum872 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56289, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143015) =
      [(56287, 2), (56288, 2), (56289, 2)])

/-- Fully split scalar CSR row 143016, above 699113. -/
theorem row_143016 : ordinaryPi (FullData.A.row (143016 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 699113) := ⟨Elkies28.K28Z008.datum877.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143016 : Fin 149155) 699113
    Elkies28.K28Z008.datum877.translatedRoot Elkies28.K28Z008.datum878.translatedRoot Elkies28.K28Z008.datum879.translatedRoot
    Elkies28.K28Z008.datum877.exponent Elkies28.K28Z008.datum878.exponent Elkies28.K28Z008.datum879.exponent
    Elkies28.K28Z008.datum877.root Elkies28.K28Z008.datum878.root Elkies28.K28Z008.datum879.root
    56294 56295 56296
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum877 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum877 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum877 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum877 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum877 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56294, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum878 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum878 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum878 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum878 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum878 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56295, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum879 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum879 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum879 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum879 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum879 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56296, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143016) =
      [(56294, 2), (56295, 2), (56296, 2)])

/-- Fully split scalar CSR row 143017, above 699217. -/
theorem row_143017 : ordinaryPi (FullData.A.row (143017 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 699217) := ⟨Elkies28.K28Z008.datum885.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143017 : Fin 149155) 699217
    Elkies28.K28Z008.datum885.translatedRoot Elkies28.K28Z008.datum886.translatedRoot Elkies28.K28Z008.datum887.translatedRoot
    Elkies28.K28Z008.datum885.exponent Elkies28.K28Z008.datum886.exponent Elkies28.K28Z008.datum887.exponent
    Elkies28.K28Z008.datum885.root Elkies28.K28Z008.datum886.root Elkies28.K28Z008.datum887.root
    56302 56303 56304
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum885 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum885 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum885 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum885 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum885 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56302, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum886 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum886 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum886 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum886 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum886 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56303, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum887 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum887 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum887 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum887 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum887 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56304, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143017) =
      [(56302, 2), (56303, 2), (56304, 2)])

/-- Fully split scalar CSR row 143018, above 699271. -/
theorem row_143018 : ordinaryPi (FullData.A.row (143018 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 699271) := ⟨Elkies28.K28Z008.datum888.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143018 : Fin 149155) 699271
    Elkies28.K28Z008.datum888.translatedRoot Elkies28.K28Z008.datum889.translatedRoot Elkies28.K28Z008.datum890.translatedRoot
    Elkies28.K28Z008.datum888.exponent Elkies28.K28Z008.datum889.exponent Elkies28.K28Z008.datum890.exponent
    Elkies28.K28Z008.datum888.root Elkies28.K28Z008.datum889.root Elkies28.K28Z008.datum890.root
    56305 56306 56307
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum888 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum888 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum888 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum888 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum888 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56305, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum889 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum889 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum889 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum889 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum889 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56306, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum890 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum890 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum890 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum890 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum890 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56307, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143018) =
      [(56305, 2), (56306, 2), (56307, 2)])

/-- Fully split scalar CSR row 143019, above 699289. -/
theorem row_143019 : ordinaryPi (FullData.A.row (143019 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 699289) := ⟨Elkies28.K28Z008.datum892.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143019 : Fin 149155) 699289
    Elkies28.K28Z008.datum892.translatedRoot Elkies28.K28Z008.datum893.translatedRoot Elkies28.K28Z008.datum894.translatedRoot
    Elkies28.K28Z008.datum892.exponent Elkies28.K28Z008.datum893.exponent Elkies28.K28Z008.datum894.exponent
    Elkies28.K28Z008.datum892.root Elkies28.K28Z008.datum893.root Elkies28.K28Z008.datum894.root
    56309 56310 56311
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum892 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum892 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum892 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum892 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum892 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56309, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum893 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum893 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum893 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum893 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum893 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56310, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum894 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum894 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum894 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum894 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum894 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56311, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143019) =
      [(56309, 2), (56310, 2), (56311, 2)])

/-- Fully split scalar CSR row 143020, above 699299. -/
theorem row_143020 : ordinaryPi (FullData.A.row (143020 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 699299) := ⟨Elkies28.K28Z008.datum895.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143020 : Fin 149155) 699299
    Elkies28.K28Z008.datum895.translatedRoot Elkies28.K28Z008.datum896.translatedRoot Elkies28.K28Z008.datum897.translatedRoot
    Elkies28.K28Z008.datum895.exponent Elkies28.K28Z008.datum896.exponent Elkies28.K28Z008.datum897.exponent
    Elkies28.K28Z008.datum895.root Elkies28.K28Z008.datum896.root Elkies28.K28Z008.datum897.root
    56312 56313 56314
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum895 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum895 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum895 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum895 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum895 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56312, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum896 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum896 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum896 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum896 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum896 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56313, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum897 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum897 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum897 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum897 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum897 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56314, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143020) =
      [(56312, 2), (56313, 2), (56314, 2)])

/-- Fully split scalar CSR row 143021, above 699373. -/
theorem row_143021 : ordinaryPi (FullData.A.row (143021 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 699373) := ⟨Elkies28.K28Z008.datum902.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143021 : Fin 149155) 699373
    Elkies28.K28Z008.datum902.translatedRoot Elkies28.K28Z008.datum903.translatedRoot Elkies28.K28Z008.datum904.translatedRoot
    Elkies28.K28Z008.datum902.exponent Elkies28.K28Z008.datum903.exponent Elkies28.K28Z008.datum904.exponent
    Elkies28.K28Z008.datum902.root Elkies28.K28Z008.datum903.root Elkies28.K28Z008.datum904.root
    56319 56320 56321
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum902 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum902 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum902 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum902 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum902 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56319, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum903 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum903 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum903 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum903 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum903 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56320, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum904 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum904 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum904 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum904 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum904 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56321, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143021) =
      [(56319, 2), (56320, 2), (56321, 2)])

/-- Fully split scalar CSR row 143022, above 699401. -/
theorem row_143022 : ordinaryPi (FullData.A.row (143022 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 699401) := ⟨Elkies28.K28Z008.datum907.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143022 : Fin 149155) 699401
    Elkies28.K28Z008.datum907.translatedRoot Elkies28.K28Z008.datum908.translatedRoot Elkies28.K28Z008.datum909.translatedRoot
    Elkies28.K28Z008.datum907.exponent Elkies28.K28Z008.datum908.exponent Elkies28.K28Z008.datum909.exponent
    Elkies28.K28Z008.datum907.root Elkies28.K28Z008.datum908.root Elkies28.K28Z008.datum909.root
    56324 56325 56326
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum907 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum907 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum907 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum907 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum907 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56324, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum908 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum908 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum908 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum908 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum908 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56325, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum909 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum909 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum909 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum909 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum909 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56326, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143022) =
      [(56324, 2), (56325, 2), (56326, 2)])

/-- Fully split scalar CSR row 143023, above 699427. -/
theorem row_143023 : ordinaryPi (FullData.A.row (143023 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 699427) := ⟨Elkies28.K28Z008.datum910.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143023 : Fin 149155) 699427
    Elkies28.K28Z008.datum910.translatedRoot Elkies28.K28Z008.datum911.translatedRoot Elkies28.K28Z008.datum912.translatedRoot
    Elkies28.K28Z008.datum910.exponent Elkies28.K28Z008.datum911.exponent Elkies28.K28Z008.datum912.exponent
    Elkies28.K28Z008.datum910.root Elkies28.K28Z008.datum911.root Elkies28.K28Z008.datum912.root
    56327 56328 56329
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum910 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum910 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum910 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum910 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum910 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56327, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum911 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum911 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum911 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum911 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum911 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56328, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum912 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum912 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum912 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum912 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum912 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56329, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143023) =
      [(56327, 2), (56328, 2), (56329, 2)])

/-- Fully split scalar CSR row 143024, above 699469. -/
theorem row_143024 : ordinaryPi (FullData.A.row (143024 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 699469) := ⟨Elkies28.K28Z008.datum915.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143024 : Fin 149155) 699469
    Elkies28.K28Z008.datum915.translatedRoot Elkies28.K28Z008.datum916.translatedRoot Elkies28.K28Z008.datum917.translatedRoot
    Elkies28.K28Z008.datum915.exponent Elkies28.K28Z008.datum916.exponent Elkies28.K28Z008.datum917.exponent
    Elkies28.K28Z008.datum915.root Elkies28.K28Z008.datum916.root Elkies28.K28Z008.datum917.root
    56332 56333 56334
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum915 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum915 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum915 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum915 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum915 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56332, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum916 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum916 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum916 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum916 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum916 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56333, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum917 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum917 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum917 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum917 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum917 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56334, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143024) =
      [(56332, 2), (56333, 2), (56334, 2)])

/-- Fully split scalar CSR row 143025, above 699493. -/
theorem row_143025 : ordinaryPi (FullData.A.row (143025 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 699493) := ⟨Elkies28.K28Z008.datum918.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143025 : Fin 149155) 699493
    Elkies28.K28Z008.datum918.translatedRoot Elkies28.K28Z008.datum919.translatedRoot Elkies28.K28Z008.datum920.translatedRoot
    Elkies28.K28Z008.datum918.exponent Elkies28.K28Z008.datum919.exponent Elkies28.K28Z008.datum920.exponent
    Elkies28.K28Z008.datum918.root Elkies28.K28Z008.datum919.root Elkies28.K28Z008.datum920.root
    56335 56336 56337
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum918 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum918 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum918 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum918 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum918 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56335, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum919 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum919 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum919 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum919 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum919 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56336, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum920 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum920 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum920 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum920 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum920 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56337, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143025) =
      [(56335, 2), (56336, 2), (56337, 2)])

/-- Fully split scalar CSR row 143026, above 699541. -/
theorem row_143026 : ordinaryPi (FullData.A.row (143026 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 699541) := ⟨Elkies28.K28Z008.datum923.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143026 : Fin 149155) 699541
    Elkies28.K28Z008.datum923.translatedRoot Elkies28.K28Z008.datum924.translatedRoot Elkies28.K28Z008.datum925.translatedRoot
    Elkies28.K28Z008.datum923.exponent Elkies28.K28Z008.datum924.exponent Elkies28.K28Z008.datum925.exponent
    Elkies28.K28Z008.datum923.root Elkies28.K28Z008.datum924.root Elkies28.K28Z008.datum925.root
    56340 56341 56342
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum923 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum923 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum923 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum923 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum923 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56340, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum924 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum924 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum924 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum924 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum924 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56341, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum925 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum925 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum925 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum925 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum925 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56342, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143026) =
      [(56340, 2), (56341, 2), (56342, 2)])

/-- Fully split scalar CSR row 143027, above 699617. -/
theorem row_143027 : ordinaryPi (FullData.A.row (143027 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 699617) := ⟨Elkies28.K28Z008.datum928.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143027 : Fin 149155) 699617
    Elkies28.K28Z008.datum928.translatedRoot Elkies28.K28Z008.datum929.translatedRoot Elkies28.K28Z008.datum930.translatedRoot
    Elkies28.K28Z008.datum928.exponent Elkies28.K28Z008.datum929.exponent Elkies28.K28Z008.datum930.exponent
    Elkies28.K28Z008.datum928.root Elkies28.K28Z008.datum929.root Elkies28.K28Z008.datum930.root
    56345 56346 56347
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum928 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum928 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum928 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum928 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum928 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56345, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum929 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum929 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum929 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum929 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum929 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56346, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum930 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum930 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum930 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum930 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum930 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56347, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143027) =
      [(56345, 2), (56346, 2), (56347, 2)])

/-- Fully split scalar CSR row 143028, above 699733. -/
theorem row_143028 : ordinaryPi (FullData.A.row (143028 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 699733) := ⟨Elkies28.K28Z008.datum933.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143028 : Fin 149155) 699733
    Elkies28.K28Z008.datum933.translatedRoot Elkies28.K28Z008.datum934.translatedRoot Elkies28.K28Z008.datum935.translatedRoot
    Elkies28.K28Z008.datum933.exponent Elkies28.K28Z008.datum934.exponent Elkies28.K28Z008.datum935.exponent
    Elkies28.K28Z008.datum933.root Elkies28.K28Z008.datum934.root Elkies28.K28Z008.datum935.root
    56350 56351 56352
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum933 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum933 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum933 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum933 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum933 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56350, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum934 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum934 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum934 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum934 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum934 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56351, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum935 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum935 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum935 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum935 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum935 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56352, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143028) =
      [(56350, 2), (56351, 2), (56352, 2)])

/-- Fully split scalar CSR row 143029, above 699931. -/
theorem row_143029 : ordinaryPi (FullData.A.row (143029 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 699931) := ⟨Elkies28.K28Z008.datum942.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143029 : Fin 149155) 699931
    Elkies28.K28Z008.datum942.translatedRoot Elkies28.K28Z008.datum943.translatedRoot Elkies28.K28Z008.datum944.translatedRoot
    Elkies28.K28Z008.datum942.exponent Elkies28.K28Z008.datum943.exponent Elkies28.K28Z008.datum944.exponent
    Elkies28.K28Z008.datum942.root Elkies28.K28Z008.datum943.root Elkies28.K28Z008.datum944.root
    56359 56360 56361
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum942 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum942 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum942 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum942 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum942 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56359, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum943 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum943 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum943 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum943 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum943 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56360, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum944 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum944 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum944 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum944 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum944 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56361, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143029) =
      [(56359, 2), (56360, 2), (56361, 2)])

/-- Fully split scalar CSR row 143030, above 699961. -/
theorem row_143030 : ordinaryPi (FullData.A.row (143030 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 699961) := ⟨Elkies28.K28Z008.datum946.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143030 : Fin 149155) 699961
    Elkies28.K28Z008.datum946.translatedRoot Elkies28.K28Z008.datum947.translatedRoot Elkies28.K28Z008.datum948.translatedRoot
    Elkies28.K28Z008.datum946.exponent Elkies28.K28Z008.datum947.exponent Elkies28.K28Z008.datum948.exponent
    Elkies28.K28Z008.datum946.root Elkies28.K28Z008.datum947.root Elkies28.K28Z008.datum948.root
    56363 56364 56365
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum946 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum946 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum946 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum946 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum946 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56363, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum947 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum947 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum947 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum947 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum947 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56364, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum948 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum948 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum948 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum948 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum948 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56365, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143030) =
      [(56363, 2), (56364, 2), (56365, 2)])

/-- Fully split scalar CSR row 143031, above 699967. -/
theorem row_143031 : ordinaryPi (FullData.A.row (143031 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 699967) := ⟨Elkies28.K28Z008.datum949.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143031 : Fin 149155) 699967
    Elkies28.K28Z008.datum949.translatedRoot Elkies28.K28Z008.datum950.translatedRoot Elkies28.K28Z008.datum951.translatedRoot
    Elkies28.K28Z008.datum949.exponent Elkies28.K28Z008.datum950.exponent Elkies28.K28Z008.datum951.exponent
    Elkies28.K28Z008.datum949.root Elkies28.K28Z008.datum950.root Elkies28.K28Z008.datum951.root
    56366 56367 56368
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum949 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum949 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum949 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum949 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum949 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56366, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum950 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum950 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum950 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum950 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum950 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56367, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum951 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum951 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum951 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum951 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum951 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56368, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143031) =
      [(56366, 2), (56367, 2), (56368, 2)])

/-- Fully split scalar CSR row 143032, above 700087. -/
theorem row_143032 : ordinaryPi (FullData.A.row (143032 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 700087) := ⟨Elkies28.K28Z008.datum956.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143032 : Fin 149155) 700087
    Elkies28.K28Z008.datum956.translatedRoot Elkies28.K28Z008.datum957.translatedRoot Elkies28.K28Z008.datum958.translatedRoot
    Elkies28.K28Z008.datum956.exponent Elkies28.K28Z008.datum957.exponent Elkies28.K28Z008.datum958.exponent
    Elkies28.K28Z008.datum956.root Elkies28.K28Z008.datum957.root Elkies28.K28Z008.datum958.root
    56373 56374 56375
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum956 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum956 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum956 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum956 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum956 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56373, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum957 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum957 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum957 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum957 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum957 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56374, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum958 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum958 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum958 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum958 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum958 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56375, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143032) =
      [(56373, 2), (56374, 2), (56375, 2)])

/-- Fully split scalar CSR row 143033, above 700223. -/
theorem row_143033 : ordinaryPi (FullData.A.row (143033 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 700223) := ⟨Elkies28.K28Z008.datum965.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143033 : Fin 149155) 700223
    Elkies28.K28Z008.datum965.translatedRoot Elkies28.K28Z008.datum966.translatedRoot Elkies28.K28Z008.datum967.translatedRoot
    Elkies28.K28Z008.datum965.exponent Elkies28.K28Z008.datum966.exponent Elkies28.K28Z008.datum967.exponent
    Elkies28.K28Z008.datum965.root Elkies28.K28Z008.datum966.root Elkies28.K28Z008.datum967.root
    56382 56383 56384
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum965 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum965 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum965 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum965 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum965 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56382, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum966 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum966 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum966 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum966 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum966 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56383, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum967 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum967 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum967 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum967 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum967 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56384, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143033) =
      [(56382, 2), (56383, 2), (56384, 2)])

/-- Fully split scalar CSR row 143034, above 700237. -/
theorem row_143034 : ordinaryPi (FullData.A.row (143034 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 700237) := ⟨Elkies28.K28Z008.datum968.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143034 : Fin 149155) 700237
    Elkies28.K28Z008.datum968.translatedRoot Elkies28.K28Z008.datum969.translatedRoot Elkies28.K28Z008.datum970.translatedRoot
    Elkies28.K28Z008.datum968.exponent Elkies28.K28Z008.datum969.exponent Elkies28.K28Z008.datum970.exponent
    Elkies28.K28Z008.datum968.root Elkies28.K28Z008.datum969.root Elkies28.K28Z008.datum970.root
    56385 56386 56387
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum968 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum968 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum968 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum968 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum968 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56385, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum969 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum969 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum969 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum969 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum969 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56386, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum970 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum970 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum970 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum970 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum970 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56387, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143034) =
      [(56385, 2), (56386, 2), (56387, 2)])

/-- Fully split scalar CSR row 143035, above 700241. -/
theorem row_143035 : ordinaryPi (FullData.A.row (143035 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 700241) := ⟨Elkies28.K28Z008.datum971.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143035 : Fin 149155) 700241
    Elkies28.K28Z008.datum971.translatedRoot Elkies28.K28Z008.datum972.translatedRoot Elkies28.K28Z008.datum973.translatedRoot
    Elkies28.K28Z008.datum971.exponent Elkies28.K28Z008.datum972.exponent Elkies28.K28Z008.datum973.exponent
    Elkies28.K28Z008.datum971.root Elkies28.K28Z008.datum972.root Elkies28.K28Z008.datum973.root
    56388 56389 56390
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum971 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum971 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum971 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum971 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum971 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56388, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum972 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum972 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum972 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum972 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum972 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56389, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum973 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum973 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum973 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum973 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum973 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56390, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143035) =
      [(56388, 2), (56389, 2), (56390, 2)])

/-- Fully split scalar CSR row 143036, above 700277. -/
theorem row_143036 : ordinaryPi (FullData.A.row (143036 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 700277) := ⟨Elkies28.K28Z008.datum974.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143036 : Fin 149155) 700277
    Elkies28.K28Z008.datum974.translatedRoot Elkies28.K28Z008.datum975.translatedRoot Elkies28.K28Z008.datum976.translatedRoot
    Elkies28.K28Z008.datum974.exponent Elkies28.K28Z008.datum975.exponent Elkies28.K28Z008.datum976.exponent
    Elkies28.K28Z008.datum974.root Elkies28.K28Z008.datum975.root Elkies28.K28Z008.datum976.root
    56391 56392 56393
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum974 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum974 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum974 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum974 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum974 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56391, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum975 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum975 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum975 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum975 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum975 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56392, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum976 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum976 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum976 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum976 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum976 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56393, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143036) =
      [(56391, 2), (56392, 2), (56393, 2)])

/-- Fully split scalar CSR row 143037, above 700387. -/
theorem row_143037 : ordinaryPi (FullData.A.row (143037 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 700387) := ⟨Elkies28.K28Z008.datum982.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143037 : Fin 149155) 700387
    Elkies28.K28Z008.datum982.translatedRoot Elkies28.K28Z008.datum983.translatedRoot Elkies28.K28Z008.datum984.translatedRoot
    Elkies28.K28Z008.datum982.exponent Elkies28.K28Z008.datum983.exponent Elkies28.K28Z008.datum984.exponent
    Elkies28.K28Z008.datum982.root Elkies28.K28Z008.datum983.root Elkies28.K28Z008.datum984.root
    56399 56400 56401
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum982 ∈ Elkies28.K28C281.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum982 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum982 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum982 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum982 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56399, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum983 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum983 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum983 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum983 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum983 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56400, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum984 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum984 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum984 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum984 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum984 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56401, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143037) =
      [(56399, 2), (56400, 2), (56401, 2)])

/-- Fully split scalar CSR row 143038, above 700433. -/
theorem row_143038 : ordinaryPi (FullData.A.row (143038 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 700433) := ⟨Elkies28.K28Z008.datum986.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143038 : Fin 149155) 700433
    Elkies28.K28Z008.datum986.translatedRoot Elkies28.K28Z008.datum987.translatedRoot Elkies28.K28Z008.datum988.translatedRoot
    Elkies28.K28Z008.datum986.exponent Elkies28.K28Z008.datum987.exponent Elkies28.K28Z008.datum988.exponent
    Elkies28.K28Z008.datum986.root Elkies28.K28Z008.datum987.root Elkies28.K28Z008.datum988.root
    56403 56404 56405
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum986 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum986 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum986 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum986 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum986 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56403, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum987 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum987 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum987 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum987 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum987 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56404, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum988 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum988 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum988 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum988 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum988 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56405, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143038) =
      [(56403, 2), (56404, 2), (56405, 2)])

/-- Fully split scalar CSR row 143039, above 700571. -/
theorem row_143039 : ordinaryPi (FullData.A.row (143039 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 700571) := ⟨Elkies28.K28Z008.datum991.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143039 : Fin 149155) 700571
    Elkies28.K28Z008.datum991.translatedRoot Elkies28.K28Z008.datum992.translatedRoot Elkies28.K28Z008.datum993.translatedRoot
    Elkies28.K28Z008.datum991.exponent Elkies28.K28Z008.datum992.exponent Elkies28.K28Z008.datum993.exponent
    Elkies28.K28Z008.datum991.root Elkies28.K28Z008.datum992.root Elkies28.K28Z008.datum993.root
    56408 56409 56410
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum991 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum991 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum991 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum991 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum991 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56408, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum992 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum992 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum992 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum992 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum992 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56409, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum993 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum993 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum993 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum993 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum993 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56410, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143039) =
      [(56408, 2), (56409, 2), (56410, 2)])

/-- Fully split scalar CSR row 143040, above 700639. -/
theorem row_143040 : ordinaryPi (FullData.A.row (143040 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 700639) := ⟨Elkies28.K28Z008.datum996.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143040 : Fin 149155) 700639
    Elkies28.K28Z008.datum996.translatedRoot Elkies28.K28Z008.datum997.translatedRoot Elkies28.K28Z008.datum998.translatedRoot
    Elkies28.K28Z008.datum996.exponent Elkies28.K28Z008.datum997.exponent Elkies28.K28Z008.datum998.exponent
    Elkies28.K28Z008.datum996.root Elkies28.K28Z008.datum997.root Elkies28.K28Z008.datum998.root
    56413 56414 56415
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum996 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum996 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum996 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum996 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum996 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56413, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum997 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum997 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum997 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum997 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum997 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56414, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum998 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum998 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum998 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum998 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum998 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56415, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143040) =
      [(56413, 2), (56414, 2), (56415, 2)])

/-- Fully split scalar CSR row 143041, above 700759. -/
theorem row_143041 : ordinaryPi (FullData.A.row (143041 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 700759) := ⟨Elkies28.K28Z009.datum001.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143041 : Fin 149155) 700759
    Elkies28.K28Z009.datum001.translatedRoot Elkies28.K28Z009.datum002.translatedRoot Elkies28.K28Z009.datum003.translatedRoot
    Elkies28.K28Z009.datum001.exponent Elkies28.K28Z009.datum002.exponent Elkies28.K28Z009.datum003.exponent
    Elkies28.K28Z009.datum001.root Elkies28.K28Z009.datum002.root Elkies28.K28Z009.datum003.root
    56418 56419 56420
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum001 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum001 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum001 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56418, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum002 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum002 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum002 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56419, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum003 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum003 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum003 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56420, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143041) =
      [(56418, 2), (56419, 2), (56420, 2)])

/-- Fully split scalar CSR row 143042, above 700789. -/
theorem row_143042 : ordinaryPi (FullData.A.row (143042 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 700789) := ⟨Elkies28.K28Z009.datum005.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143042 : Fin 149155) 700789
    Elkies28.K28Z009.datum005.translatedRoot Elkies28.K28Z009.datum006.translatedRoot Elkies28.K28Z009.datum007.translatedRoot
    Elkies28.K28Z009.datum005.exponent Elkies28.K28Z009.datum006.exponent Elkies28.K28Z009.datum007.exponent
    Elkies28.K28Z009.datum005.root Elkies28.K28Z009.datum006.root Elkies28.K28Z009.datum007.root
    56422 56423 56424
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum005 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum005 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum005 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56422, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum006 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum006 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum006 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56423, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum007 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum007 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum007 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56424, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143042) =
      [(56422, 2), (56423, 2), (56424, 2)])

/-- Fully split scalar CSR row 143043, above 701117. -/
theorem row_143043 : ordinaryPi (FullData.A.row (143043 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 701117) := ⟨Elkies28.K28Z009.datum021.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143043 : Fin 149155) 701117
    Elkies28.K28Z009.datum021.translatedRoot Elkies28.K28Z009.datum022.translatedRoot Elkies28.K28Z009.datum023.translatedRoot
    Elkies28.K28Z009.datum021.exponent Elkies28.K28Z009.datum022.exponent Elkies28.K28Z009.datum023.exponent
    Elkies28.K28Z009.datum021.root Elkies28.K28Z009.datum022.root Elkies28.K28Z009.datum023.root
    56438 56439 56440
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum021 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum021 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum021 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56438, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum022 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum022 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum022 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56439, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum023 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum023 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum023 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56440, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143043) =
      [(56438, 2), (56439, 2), (56440, 2)])

/-- Fully split scalar CSR row 143044, above 701209. -/
theorem row_143044 : ordinaryPi (FullData.A.row (143044 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 701209) := ⟨Elkies28.K28Z009.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143044 : Fin 149155) 701209
    Elkies28.K28Z009.datum026.translatedRoot Elkies28.K28Z009.datum027.translatedRoot Elkies28.K28Z009.datum028.translatedRoot
    Elkies28.K28Z009.datum026.exponent Elkies28.K28Z009.datum027.exponent Elkies28.K28Z009.datum028.exponent
    Elkies28.K28Z009.datum026.root Elkies28.K28Z009.datum027.root Elkies28.K28Z009.datum028.root
    56443 56444 56445
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum026 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum026 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum026 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56443, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum027 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum027 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum027 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56444, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum028 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum028 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum028 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56445, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143044) =
      [(56443, 2), (56444, 2), (56445, 2)])

/-- Fully split scalar CSR row 143045, above 701329. -/
theorem row_143045 : ordinaryPi (FullData.A.row (143045 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 701329) := ⟨Elkies28.K28Z009.datum035.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143045 : Fin 149155) 701329
    Elkies28.K28Z009.datum035.translatedRoot Elkies28.K28Z009.datum036.translatedRoot Elkies28.K28Z009.datum037.translatedRoot
    Elkies28.K28Z009.datum035.exponent Elkies28.K28Z009.datum036.exponent Elkies28.K28Z009.datum037.exponent
    Elkies28.K28Z009.datum035.root Elkies28.K28Z009.datum036.root Elkies28.K28Z009.datum037.root
    56452 56453 56454
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum035 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum035 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum035 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56452, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum036 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum036 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum036 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56453, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum037 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum037 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum037 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56454, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143045) =
      [(56452, 2), (56453, 2), (56454, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
