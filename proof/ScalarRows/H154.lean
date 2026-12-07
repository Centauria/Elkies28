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
/-- Fully split scalar CSR row 149046, above 1194253. -/
theorem row_149046 : ordinaryPi (FullData.A.row (149046 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1194253) := ⟨Elkies28.K28Z044.datum920.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149046 : Fin 149155) 1194253
    Elkies28.K28Z044.datum920.translatedRoot Elkies28.K28Z044.datum921.translatedRoot Elkies28.K28Z044.datum922.translatedRoot
    Elkies28.K28Z044.datum920.exponent Elkies28.K28Z044.datum921.exponent Elkies28.K28Z044.datum922.exponent
    Elkies28.K28Z044.datum920.root Elkies28.K28Z044.datum921.root Elkies28.K28Z044.datum922.root
    92337 92338 92339
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum920 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum920 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum920 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum920 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum920 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92337, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum921 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum921 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum921 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum921 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum921 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum922 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum922 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum922 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum922 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum922 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92339, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149046) =
      [(92337, 2), (92338, 2), (92339, 2)])

/-- Fully split scalar CSR row 149047, above 1194329. -/
theorem row_149047 : ordinaryPi (FullData.A.row (149047 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1194329) := ⟨Elkies28.K28Z044.datum925.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149047 : Fin 149155) 1194329
    Elkies28.K28Z044.datum925.translatedRoot Elkies28.K28Z044.datum926.translatedRoot Elkies28.K28Z044.datum927.translatedRoot
    Elkies28.K28Z044.datum925.exponent Elkies28.K28Z044.datum926.exponent Elkies28.K28Z044.datum927.exponent
    Elkies28.K28Z044.datum925.root Elkies28.K28Z044.datum926.root Elkies28.K28Z044.datum927.root
    92342 92343 92344
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum925 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum925 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum925 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum925 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum925 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92342, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum926 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum926 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum926 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum926 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum926 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92343, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum927 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum927 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum927 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum927 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum927 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92344, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149047) =
      [(92342, 2), (92343, 2), (92344, 2)])

/-- Fully split scalar CSR row 149048, above 1194373. -/
theorem row_149048 : ordinaryPi (FullData.A.row (149048 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1194373) := ⟨Elkies28.K28Z044.datum929.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149048 : Fin 149155) 1194373
    Elkies28.K28Z044.datum929.translatedRoot Elkies28.K28Z044.datum930.translatedRoot Elkies28.K28Z044.datum931.translatedRoot
    Elkies28.K28Z044.datum929.exponent Elkies28.K28Z044.datum930.exponent Elkies28.K28Z044.datum931.exponent
    Elkies28.K28Z044.datum929.root Elkies28.K28Z044.datum930.root Elkies28.K28Z044.datum931.root
    92346 92347 92348
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum929 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum929 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum929 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum929 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum929 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92346, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum930 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum930 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum930 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum930 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum930 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92347, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum931 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum931 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum931 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum931 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum931 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92348, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149048) =
      [(92346, 2), (92347, 2), (92348, 2)])

/-- Fully split scalar CSR row 149049, above 1194493. -/
theorem row_149049 : ordinaryPi (FullData.A.row (149049 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1194493) := ⟨Elkies28.K28Z044.datum938.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149049 : Fin 149155) 1194493
    Elkies28.K28Z044.datum938.translatedRoot Elkies28.K28Z044.datum939.translatedRoot Elkies28.K28Z044.datum940.translatedRoot
    Elkies28.K28Z044.datum938.exponent Elkies28.K28Z044.datum939.exponent Elkies28.K28Z044.datum940.exponent
    Elkies28.K28Z044.datum938.root Elkies28.K28Z044.datum939.root Elkies28.K28Z044.datum940.root
    92355 92356 92357
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum938 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum938 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum938 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum938 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum938 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92355, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum939 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum939 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum939 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum939 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum939 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92356, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum940 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum940 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum940 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum940 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum940 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92357, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149049) =
      [(92355, 2), (92356, 2), (92357, 2)])

/-- Fully split scalar CSR row 149050, above 1194541. -/
theorem row_149050 : ordinaryPi (FullData.A.row (149050 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1194541) := ⟨Elkies28.K28Z044.datum942.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149050 : Fin 149155) 1194541
    Elkies28.K28Z044.datum942.translatedRoot Elkies28.K28Z044.datum943.translatedRoot Elkies28.K28Z044.datum944.translatedRoot
    Elkies28.K28Z044.datum942.exponent Elkies28.K28Z044.datum943.exponent Elkies28.K28Z044.datum944.exponent
    Elkies28.K28Z044.datum942.root Elkies28.K28Z044.datum943.root Elkies28.K28Z044.datum944.root
    92359 92360 92361
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum942 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum942 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum942 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum942 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum942 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92359, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum943 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum943 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum943 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum943 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum943 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92360, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum944 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum944 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum944 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum944 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum944 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92361, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149050) =
      [(92359, 2), (92360, 2), (92361, 2)])

/-- Fully split scalar CSR row 149051, above 1194593. -/
theorem row_149051 : ordinaryPi (FullData.A.row (149051 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1194593) := ⟨Elkies28.K28Z044.datum947.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149051 : Fin 149155) 1194593
    Elkies28.K28Z044.datum947.translatedRoot Elkies28.K28Z044.datum948.translatedRoot Elkies28.K28Z044.datum949.translatedRoot
    Elkies28.K28Z044.datum947.exponent Elkies28.K28Z044.datum948.exponent Elkies28.K28Z044.datum949.exponent
    Elkies28.K28Z044.datum947.root Elkies28.K28Z044.datum948.root Elkies28.K28Z044.datum949.root
    92364 92365 92366
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum947 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum947 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum947 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum947 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum947 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92364, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum948 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum948 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum948 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum948 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum948 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92365, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum949 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum949 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum949 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum949 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum949 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92366, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149051) =
      [(92364, 2), (92365, 2), (92366, 2)])

/-- Fully split scalar CSR row 149052, above 1194667. -/
theorem row_149052 : ordinaryPi (FullData.A.row (149052 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1194667) := ⟨Elkies28.K28Z044.datum952.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149052 : Fin 149155) 1194667
    Elkies28.K28Z044.datum952.translatedRoot Elkies28.K28Z044.datum953.translatedRoot Elkies28.K28Z044.datum954.translatedRoot
    Elkies28.K28Z044.datum952.exponent Elkies28.K28Z044.datum953.exponent Elkies28.K28Z044.datum954.exponent
    Elkies28.K28Z044.datum952.root Elkies28.K28Z044.datum953.root Elkies28.K28Z044.datum954.root
    92369 92370 92371
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum952 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum952 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum952 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum952 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum952 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92369, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum953 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum953 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum953 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum953 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum953 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92370, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum954 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum954 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum954 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum954 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum954 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92371, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149052) =
      [(92369, 2), (92370, 2), (92371, 2)])

/-- Fully split scalar CSR row 149053, above 1194769. -/
theorem row_149053 : ordinaryPi (FullData.A.row (149053 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1194769) := ⟨Elkies28.K28Z044.datum962.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149053 : Fin 149155) 1194769
    Elkies28.K28Z044.datum962.translatedRoot Elkies28.K28Z044.datum963.translatedRoot Elkies28.K28Z044.datum964.translatedRoot
    Elkies28.K28Z044.datum962.exponent Elkies28.K28Z044.datum963.exponent Elkies28.K28Z044.datum964.exponent
    Elkies28.K28Z044.datum962.root Elkies28.K28Z044.datum963.root Elkies28.K28Z044.datum964.root
    92379 92380 92381
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum962 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum962 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum962 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum962 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum962 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92379, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum963 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum963 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum963 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum963 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum963 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92380, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum964 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum964 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum964 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum964 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum964 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92381, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149053) =
      [(92379, 2), (92380, 2), (92381, 2)])

/-- Fully split scalar CSR row 149054, above 1194797. -/
theorem row_149054 : ordinaryPi (FullData.A.row (149054 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1194797) := ⟨Elkies28.K28Z044.datum965.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149054 : Fin 149155) 1194797
    Elkies28.K28Z044.datum965.translatedRoot Elkies28.K28Z044.datum966.translatedRoot Elkies28.K28Z044.datum967.translatedRoot
    Elkies28.K28Z044.datum965.exponent Elkies28.K28Z044.datum966.exponent Elkies28.K28Z044.datum967.exponent
    Elkies28.K28Z044.datum965.root Elkies28.K28Z044.datum966.root Elkies28.K28Z044.datum967.root
    92382 92383 92384
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum965 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum965 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum965 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum965 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum965 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92382, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum966 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum966 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum966 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum966 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum966 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92383, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum967 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum967 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum967 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum967 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum967 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92384, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149054) =
      [(92382, 2), (92383, 2), (92384, 2)])

/-- Fully split scalar CSR row 149055, above 1194857. -/
theorem row_149055 : ordinaryPi (FullData.A.row (149055 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1194857) := ⟨Elkies28.K28Z044.datum970.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149055 : Fin 149155) 1194857
    Elkies28.K28Z044.datum970.translatedRoot Elkies28.K28Z044.datum971.translatedRoot Elkies28.K28Z044.datum972.translatedRoot
    Elkies28.K28Z044.datum970.exponent Elkies28.K28Z044.datum971.exponent Elkies28.K28Z044.datum972.exponent
    Elkies28.K28Z044.datum970.root Elkies28.K28Z044.datum971.root Elkies28.K28Z044.datum972.root
    92387 92388 92389
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum970 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum970 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum970 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum970 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum970 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92387, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum971 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum971 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum971 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum971 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum971 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92388, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum972 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum972 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum972 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum972 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum972 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92389, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149055) =
      [(92387, 2), (92388, 2), (92389, 2)])

/-- Fully split scalar CSR row 149056, above 1194877. -/
theorem row_149056 : ordinaryPi (FullData.A.row (149056 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1194877) := ⟨Elkies28.K28Z044.datum973.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149056 : Fin 149155) 1194877
    Elkies28.K28Z044.datum973.translatedRoot Elkies28.K28Z044.datum974.translatedRoot Elkies28.K28Z044.datum975.translatedRoot
    Elkies28.K28Z044.datum973.exponent Elkies28.K28Z044.datum974.exponent Elkies28.K28Z044.datum975.exponent
    Elkies28.K28Z044.datum973.root Elkies28.K28Z044.datum974.root Elkies28.K28Z044.datum975.root
    92390 92391 92392
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum973 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum973 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum973 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum973 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum973 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92390, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum974 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum974 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum974 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum974 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum974 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92391, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum975 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum975 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum975 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum975 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum975 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92392, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149056) =
      [(92390, 2), (92391, 2), (92392, 2)])

/-- Fully split scalar CSR row 149057, above 1194899. -/
theorem row_149057 : ordinaryPi (FullData.A.row (149057 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1194899) := ⟨Elkies28.K28Z044.datum978.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149057 : Fin 149155) 1194899
    Elkies28.K28Z044.datum978.translatedRoot Elkies28.K28Z044.datum979.translatedRoot Elkies28.K28Z044.datum980.translatedRoot
    Elkies28.K28Z044.datum978.exponent Elkies28.K28Z044.datum979.exponent Elkies28.K28Z044.datum980.exponent
    Elkies28.K28Z044.datum978.root Elkies28.K28Z044.datum979.root Elkies28.K28Z044.datum980.root
    92395 92396 92397
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum978 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum978 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum978 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum978 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum978 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92395, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum979 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum979 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum979 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum979 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum979 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92396, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum980 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum980 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum980 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum980 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum980 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92397, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149057) =
      [(92395, 2), (92396, 2), (92397, 2)])

/-- Fully split scalar CSR row 149058, above 1194971. -/
theorem row_149058 : ordinaryPi (FullData.A.row (149058 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1194971) := ⟨Elkies28.K28Z044.datum985.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149058 : Fin 149155) 1194971
    Elkies28.K28Z044.datum985.translatedRoot Elkies28.K28Z044.datum986.translatedRoot Elkies28.K28Z044.datum987.translatedRoot
    Elkies28.K28Z044.datum985.exponent Elkies28.K28Z044.datum986.exponent Elkies28.K28Z044.datum987.exponent
    Elkies28.K28Z044.datum985.root Elkies28.K28Z044.datum986.root Elkies28.K28Z044.datum987.root
    92402 92403 92404
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum985 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum985 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum985 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum985 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum985 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92402, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum986 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum986 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum986 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum986 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum986 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92403, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum987 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum987 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum987 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum987 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum987 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92404, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149058) =
      [(92402, 2), (92403, 2), (92404, 2)])

/-- Fully split scalar CSR row 149059, above 1195021. -/
theorem row_149059 : ordinaryPi (FullData.A.row (149059 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1195021) := ⟨Elkies28.K28Z044.datum990.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149059 : Fin 149155) 1195021
    Elkies28.K28Z044.datum990.translatedRoot Elkies28.K28Z044.datum991.translatedRoot Elkies28.K28Z044.datum992.translatedRoot
    Elkies28.K28Z044.datum990.exponent Elkies28.K28Z044.datum991.exponent Elkies28.K28Z044.datum992.exponent
    Elkies28.K28Z044.datum990.root Elkies28.K28Z044.datum991.root Elkies28.K28Z044.datum992.root
    92407 92408 92409
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum990 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum990 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum990 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum990 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum990 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92407, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum991 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum991 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum991 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum991 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum991 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92408, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum992 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum992 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum992 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum992 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum992 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92409, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149059) =
      [(92407, 2), (92408, 2), (92409, 2)])

/-- Fully split scalar CSR row 149060, above 1195067. -/
theorem row_149060 : ordinaryPi (FullData.A.row (149060 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1195067) := ⟨Elkies28.K28Z044.datum994.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149060 : Fin 149155) 1195067
    Elkies28.K28Z044.datum994.translatedRoot Elkies28.K28Z044.datum995.translatedRoot Elkies28.K28Z044.datum996.translatedRoot
    Elkies28.K28Z044.datum994.exponent Elkies28.K28Z044.datum995.exponent Elkies28.K28Z044.datum996.exponent
    Elkies28.K28Z044.datum994.root Elkies28.K28Z044.datum995.root Elkies28.K28Z044.datum996.root
    92411 92412 92413
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum994 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum994 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum994 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum994 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum994 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92411, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum995 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum995 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum995 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum995 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum995 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92412, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum996 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum996 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum996 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum996 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum996 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92413, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149060) =
      [(92411, 2), (92412, 2), (92413, 2)])

/-- Fully split scalar CSR row 149061, above 1195123. -/
theorem row_149061 : ordinaryPi (FullData.A.row (149061 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1195123) := ⟨Elkies28.K28Z044.datum998.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149061 : Fin 149155) 1195123
    Elkies28.K28Z044.datum998.translatedRoot Elkies28.K28Z044.datum999.translatedRoot Elkies28.K28Z045.datum000.translatedRoot
    Elkies28.K28Z044.datum998.exponent Elkies28.K28Z044.datum999.exponent Elkies28.K28Z045.datum000.exponent
    Elkies28.K28Z044.datum998.root Elkies28.K28Z044.datum999.root Elkies28.K28Z045.datum000.root
    92415 92416 92417
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum998 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum998 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum998 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum998 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum998 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92415, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum999 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum999 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum999 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum999 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum999 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92416, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum000 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum000 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum000 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92417, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149061) =
      [(92415, 2), (92416, 2), (92417, 2)])

/-- Fully split scalar CSR row 149062, above 1195153. -/
theorem row_149062 : ordinaryPi (FullData.A.row (149062 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1195153) := ⟨Elkies28.K28Z045.datum003.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149062 : Fin 149155) 1195153
    Elkies28.K28Z045.datum003.translatedRoot Elkies28.K28Z045.datum004.translatedRoot Elkies28.K28Z045.datum005.translatedRoot
    Elkies28.K28Z045.datum003.exponent Elkies28.K28Z045.datum004.exponent Elkies28.K28Z045.datum005.exponent
    Elkies28.K28Z045.datum003.root Elkies28.K28Z045.datum004.root Elkies28.K28Z045.datum005.root
    92420 92421 92422
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum003 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum003 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum003 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92420, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum004 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum004 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum004 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92421, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum005 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum005 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum005 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92422, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149062) =
      [(92420, 2), (92421, 2), (92422, 2)])

/-- Fully split scalar CSR row 149063, above 1195217. -/
theorem row_149063 : ordinaryPi (FullData.A.row (149063 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1195217) := ⟨Elkies28.K28Z045.datum008.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149063 : Fin 149155) 1195217
    Elkies28.K28Z045.datum008.translatedRoot Elkies28.K28Z045.datum009.translatedRoot Elkies28.K28Z045.datum010.translatedRoot
    Elkies28.K28Z045.datum008.exponent Elkies28.K28Z045.datum009.exponent Elkies28.K28Z045.datum010.exponent
    Elkies28.K28Z045.datum008.root Elkies28.K28Z045.datum009.root Elkies28.K28Z045.datum010.root
    92425 92426 92427
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum008 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum008 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum008 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92425, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum009 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum009 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum009 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92426, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum010 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum010 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum010 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92427, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149063) =
      [(92425, 2), (92426, 2), (92427, 2)])

/-- Fully split scalar CSR row 149064, above 1195549. -/
theorem row_149064 : ordinaryPi (FullData.A.row (149064 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1195549) := ⟨Elkies28.K28Z045.datum021.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149064 : Fin 149155) 1195549
    Elkies28.K28Z045.datum021.translatedRoot Elkies28.K28Z045.datum022.translatedRoot Elkies28.K28Z045.datum023.translatedRoot
    Elkies28.K28Z045.datum021.exponent Elkies28.K28Z045.datum022.exponent Elkies28.K28Z045.datum023.exponent
    Elkies28.K28Z045.datum021.root Elkies28.K28Z045.datum022.root Elkies28.K28Z045.datum023.root
    92438 92439 92440
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum021 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum021 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum021 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92438, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum022 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum022 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum022 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92439, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum023 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum023 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum023 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92440, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149064) =
      [(92438, 2), (92439, 2), (92440, 2)])

/-- Fully split scalar CSR row 149065, above 1195669. -/
theorem row_149065 : ordinaryPi (FullData.A.row (149065 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1195669) := ⟨Elkies28.K28Z045.datum027.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149065 : Fin 149155) 1195669
    Elkies28.K28Z045.datum027.translatedRoot Elkies28.K28Z045.datum028.translatedRoot Elkies28.K28Z045.datum029.translatedRoot
    Elkies28.K28Z045.datum027.exponent Elkies28.K28Z045.datum028.exponent Elkies28.K28Z045.datum029.exponent
    Elkies28.K28Z045.datum027.root Elkies28.K28Z045.datum028.root Elkies28.K28Z045.datum029.root
    92444 92445 92446
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum027 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum027 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum027 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92444, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum028 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum028 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum028 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92445, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum029 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum029 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum029 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92446, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149065) =
      [(92444, 2), (92445, 2), (92446, 2)])

/-- Fully split scalar CSR row 149066, above 1195673. -/
theorem row_149066 : ordinaryPi (FullData.A.row (149066 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1195673) := ⟨Elkies28.K28Z045.datum030.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149066 : Fin 149155) 1195673
    Elkies28.K28Z045.datum030.translatedRoot Elkies28.K28Z045.datum031.translatedRoot Elkies28.K28Z045.datum032.translatedRoot
    Elkies28.K28Z045.datum030.exponent Elkies28.K28Z045.datum031.exponent Elkies28.K28Z045.datum032.exponent
    Elkies28.K28Z045.datum030.root Elkies28.K28Z045.datum031.root Elkies28.K28Z045.datum032.root
    92447 92448 92449
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum030 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum030 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum030 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92447, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum031 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum031 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum031 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92448, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum032 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum032 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum032 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92449, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149066) =
      [(92447, 2), (92448, 2), (92449, 2)])

/-- Fully split scalar CSR row 149067, above 1195681. -/
theorem row_149067 : ordinaryPi (FullData.A.row (149067 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1195681) := ⟨Elkies28.K28Z045.datum033.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149067 : Fin 149155) 1195681
    Elkies28.K28Z045.datum033.translatedRoot Elkies28.K28Z045.datum034.translatedRoot Elkies28.K28Z045.datum035.translatedRoot
    Elkies28.K28Z045.datum033.exponent Elkies28.K28Z045.datum034.exponent Elkies28.K28Z045.datum035.exponent
    Elkies28.K28Z045.datum033.root Elkies28.K28Z045.datum034.root Elkies28.K28Z045.datum035.root
    92450 92451 92452
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum033 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum033 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum033 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92450, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum034 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum034 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum034 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92451, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum035 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum035 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum035 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92452, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149067) =
      [(92450, 2), (92451, 2), (92452, 2)])

/-- Fully split scalar CSR row 149068, above 1195721. -/
theorem row_149068 : ordinaryPi (FullData.A.row (149068 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1195721) := ⟨Elkies28.K28Z045.datum038.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149068 : Fin 149155) 1195721
    Elkies28.K28Z045.datum038.translatedRoot Elkies28.K28Z045.datum039.translatedRoot Elkies28.K28Z045.datum040.translatedRoot
    Elkies28.K28Z045.datum038.exponent Elkies28.K28Z045.datum039.exponent Elkies28.K28Z045.datum040.exponent
    Elkies28.K28Z045.datum038.root Elkies28.K28Z045.datum039.root Elkies28.K28Z045.datum040.root
    92455 92456 92457
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum038 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum038 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum038 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92455, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum039 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum039 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum039 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92456, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum040 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum040 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum040 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92457, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149068) =
      [(92455, 2), (92456, 2), (92457, 2)])

/-- Fully split scalar CSR row 149069, above 1195723. -/
theorem row_149069 : ordinaryPi (FullData.A.row (149069 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1195723) := ⟨Elkies28.K28Z045.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149069 : Fin 149155) 1195723
    Elkies28.K28Z045.datum041.translatedRoot Elkies28.K28Z045.datum042.translatedRoot Elkies28.K28Z045.datum043.translatedRoot
    Elkies28.K28Z045.datum041.exponent Elkies28.K28Z045.datum042.exponent Elkies28.K28Z045.datum043.exponent
    Elkies28.K28Z045.datum041.root Elkies28.K28Z045.datum042.root Elkies28.K28Z045.datum043.root
    92458 92459 92460
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum041 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum041 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum041 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92458, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum042 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum042 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum042 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92459, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum043 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum043 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum043 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92460, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149069) =
      [(92458, 2), (92459, 2), (92460, 2)])

/-- Fully split scalar CSR row 149070, above 1195807. -/
theorem row_149070 : ordinaryPi (FullData.A.row (149070 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1195807) := ⟨Elkies28.K28Z045.datum048.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149070 : Fin 149155) 1195807
    Elkies28.K28Z045.datum048.translatedRoot Elkies28.K28Z045.datum049.translatedRoot Elkies28.K28Z045.datum050.translatedRoot
    Elkies28.K28Z045.datum048.exponent Elkies28.K28Z045.datum049.exponent Elkies28.K28Z045.datum050.exponent
    Elkies28.K28Z045.datum048.root Elkies28.K28Z045.datum049.root Elkies28.K28Z045.datum050.root
    92465 92466 92467
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum048 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum048 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum048 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92465, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum049 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum049 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum049 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92466, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum050 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum050 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum050 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92467, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149070) =
      [(92465, 2), (92466, 2), (92467, 2)])

/-- Fully split scalar CSR row 149071, above 1195811. -/
theorem row_149071 : ordinaryPi (FullData.A.row (149071 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1195811) := ⟨Elkies28.K28Z045.datum051.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149071 : Fin 149155) 1195811
    Elkies28.K28Z045.datum051.translatedRoot Elkies28.K28Z045.datum052.translatedRoot Elkies28.K28Z045.datum053.translatedRoot
    Elkies28.K28Z045.datum051.exponent Elkies28.K28Z045.datum052.exponent Elkies28.K28Z045.datum053.exponent
    Elkies28.K28Z045.datum051.root Elkies28.K28Z045.datum052.root Elkies28.K28Z045.datum053.root
    92468 92469 92470
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum051 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum051 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum051 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92468, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum052 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum052 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum052 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92469, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum053 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum053 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum053 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92470, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149071) =
      [(92468, 2), (92469, 2), (92470, 2)])

/-- Fully split scalar CSR row 149072, above 1195837. -/
theorem row_149072 : ordinaryPi (FullData.A.row (149072 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1195837) := ⟨Elkies28.K28Z045.datum054.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149072 : Fin 149155) 1195837
    Elkies28.K28Z045.datum054.translatedRoot Elkies28.K28Z045.datum055.translatedRoot Elkies28.K28Z045.datum056.translatedRoot
    Elkies28.K28Z045.datum054.exponent Elkies28.K28Z045.datum055.exponent Elkies28.K28Z045.datum056.exponent
    Elkies28.K28Z045.datum054.root Elkies28.K28Z045.datum055.root Elkies28.K28Z045.datum056.root
    92471 92472 92473
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum054 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum054 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum054 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92471, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum055 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum055 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum055 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92472, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum056 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum056 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum056 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92473, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149072) =
      [(92471, 2), (92472, 2), (92473, 2)])

/-- Fully split scalar CSR row 149073, above 1195891. -/
theorem row_149073 : ordinaryPi (FullData.A.row (149073 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1195891) := ⟨Elkies28.K28Z045.datum058.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149073 : Fin 149155) 1195891
    Elkies28.K28Z045.datum058.translatedRoot Elkies28.K28Z045.datum059.translatedRoot Elkies28.K28Z045.datum060.translatedRoot
    Elkies28.K28Z045.datum058.exponent Elkies28.K28Z045.datum059.exponent Elkies28.K28Z045.datum060.exponent
    Elkies28.K28Z045.datum058.root Elkies28.K28Z045.datum059.root Elkies28.K28Z045.datum060.root
    92475 92476 92477
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum058 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum058 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum058 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92475, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum059 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum059 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum059 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92476, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum060 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum060 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum060 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92477, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149073) =
      [(92475, 2), (92476, 2), (92477, 2)])

/-- Fully split scalar CSR row 149074, above 1195897. -/
theorem row_149074 : ordinaryPi (FullData.A.row (149074 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1195897) := ⟨Elkies28.K28Z045.datum061.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149074 : Fin 149155) 1195897
    Elkies28.K28Z045.datum061.translatedRoot Elkies28.K28Z045.datum062.translatedRoot Elkies28.K28Z045.datum063.translatedRoot
    Elkies28.K28Z045.datum061.exponent Elkies28.K28Z045.datum062.exponent Elkies28.K28Z045.datum063.exponent
    Elkies28.K28Z045.datum061.root Elkies28.K28Z045.datum062.root Elkies28.K28Z045.datum063.root
    92478 92479 92480
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum061 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum061 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum061 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92478, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum062 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum062 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum062 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92479, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum063 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum063 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum063 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92480, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149074) =
      [(92478, 2), (92479, 2), (92480, 2)])

/-- Fully split scalar CSR row 149075, above 1195907. -/
theorem row_149075 : ordinaryPi (FullData.A.row (149075 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1195907) := ⟨Elkies28.K28Z045.datum064.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149075 : Fin 149155) 1195907
    Elkies28.K28Z045.datum064.translatedRoot Elkies28.K28Z045.datum065.translatedRoot Elkies28.K28Z045.datum066.translatedRoot
    Elkies28.K28Z045.datum064.exponent Elkies28.K28Z045.datum065.exponent Elkies28.K28Z045.datum066.exponent
    Elkies28.K28Z045.datum064.root Elkies28.K28Z045.datum065.root Elkies28.K28Z045.datum066.root
    92481 92482 92483
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum064 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum064 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum064 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92481, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum065 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum065 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum065 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92482, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum066 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum066 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum066 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92483, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149075) =
      [(92481, 2), (92482, 2), (92483, 2)])

/-- Fully split scalar CSR row 149076, above 1195927. -/
theorem row_149076 : ordinaryPi (FullData.A.row (149076 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1195927) := ⟨Elkies28.K28Z045.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149076 : Fin 149155) 1195927
    Elkies28.K28Z045.datum067.translatedRoot Elkies28.K28Z045.datum068.translatedRoot Elkies28.K28Z045.datum069.translatedRoot
    Elkies28.K28Z045.datum067.exponent Elkies28.K28Z045.datum068.exponent Elkies28.K28Z045.datum069.exponent
    Elkies28.K28Z045.datum067.root Elkies28.K28Z045.datum068.root Elkies28.K28Z045.datum069.root
    92484 92485 92486
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum067 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum067 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum067 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92484, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum068 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum068 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum068 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92485, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum069 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum069 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum069 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92486, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149076) =
      [(92484, 2), (92485, 2), (92486, 2)])

/-- Fully split scalar CSR row 149077, above 1195979. -/
theorem row_149077 : ordinaryPi (FullData.A.row (149077 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1195979) := ⟨Elkies28.K28Z045.datum070.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149077 : Fin 149155) 1195979
    Elkies28.K28Z045.datum070.translatedRoot Elkies28.K28Z045.datum071.translatedRoot Elkies28.K28Z045.datum072.translatedRoot
    Elkies28.K28Z045.datum070.exponent Elkies28.K28Z045.datum071.exponent Elkies28.K28Z045.datum072.exponent
    Elkies28.K28Z045.datum070.root Elkies28.K28Z045.datum071.root Elkies28.K28Z045.datum072.root
    92487 92488 92489
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum070 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum070 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum070 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92487, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum071 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum071 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum071 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92488, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum072 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum072 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum072 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92489, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149077) =
      [(92487, 2), (92488, 2), (92489, 2)])

/-- Fully split scalar CSR row 149078, above 1196029. -/
theorem row_149078 : ordinaryPi (FullData.A.row (149078 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1196029) := ⟨Elkies28.K28Z045.datum075.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149078 : Fin 149155) 1196029
    Elkies28.K28Z045.datum075.translatedRoot Elkies28.K28Z045.datum076.translatedRoot Elkies28.K28Z045.datum077.translatedRoot
    Elkies28.K28Z045.datum075.exponent Elkies28.K28Z045.datum076.exponent Elkies28.K28Z045.datum077.exponent
    Elkies28.K28Z045.datum075.root Elkies28.K28Z045.datum076.root Elkies28.K28Z045.datum077.root
    92492 92493 92494
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum075 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum075 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum075 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92492, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum076 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum076 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum076 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92493, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum077 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum077 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum077 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92494, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149078) =
      [(92492, 2), (92493, 2), (92494, 2)])

/-- Fully split scalar CSR row 149079, above 1196089. -/
theorem row_149079 : ordinaryPi (FullData.A.row (149079 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1196089) := ⟨Elkies28.K28Z045.datum080.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149079 : Fin 149155) 1196089
    Elkies28.K28Z045.datum080.translatedRoot Elkies28.K28Z045.datum081.translatedRoot Elkies28.K28Z045.datum082.translatedRoot
    Elkies28.K28Z045.datum080.exponent Elkies28.K28Z045.datum081.exponent Elkies28.K28Z045.datum082.exponent
    Elkies28.K28Z045.datum080.root Elkies28.K28Z045.datum081.root Elkies28.K28Z045.datum082.root
    92497 92498 92499
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum080 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum080 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum080 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92497, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum081 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum081 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum081 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92498, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum082 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum082 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum082 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92499, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149079) =
      [(92497, 2), (92498, 2), (92499, 2)])

/-- Fully split scalar CSR row 149080, above 1196141. -/
theorem row_149080 : ordinaryPi (FullData.A.row (149080 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1196141) := ⟨Elkies28.K28Z045.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149080 : Fin 149155) 1196141
    Elkies28.K28Z045.datum084.translatedRoot Elkies28.K28Z045.datum085.translatedRoot Elkies28.K28Z045.datum086.translatedRoot
    Elkies28.K28Z045.datum084.exponent Elkies28.K28Z045.datum085.exponent Elkies28.K28Z045.datum086.exponent
    Elkies28.K28Z045.datum084.root Elkies28.K28Z045.datum085.root Elkies28.K28Z045.datum086.root
    92501 92502 92503
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum084 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum084 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum084 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92501, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum085 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum085 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum085 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92502, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum086 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum086 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum086 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92503, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149080) =
      [(92501, 2), (92502, 2), (92503, 2)])

/-- Fully split scalar CSR row 149081, above 1196219. -/
theorem row_149081 : ordinaryPi (FullData.A.row (149081 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1196219) := ⟨Elkies28.K28Z045.datum088.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149081 : Fin 149155) 1196219
    Elkies28.K28Z045.datum088.translatedRoot Elkies28.K28Z045.datum089.translatedRoot Elkies28.K28Z045.datum090.translatedRoot
    Elkies28.K28Z045.datum088.exponent Elkies28.K28Z045.datum089.exponent Elkies28.K28Z045.datum090.exponent
    Elkies28.K28Z045.datum088.root Elkies28.K28Z045.datum089.root Elkies28.K28Z045.datum090.root
    92505 92506 92507
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum088 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum088 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum088 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92505, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum089 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum089 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum089 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92506, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum090 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum090 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum090 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92507, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149081) =
      [(92505, 2), (92506, 2), (92507, 2)])

/-- Fully split scalar CSR row 149082, above 1196231. -/
theorem row_149082 : ordinaryPi (FullData.A.row (149082 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1196231) := ⟨Elkies28.K28Z045.datum091.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149082 : Fin 149155) 1196231
    Elkies28.K28Z045.datum091.translatedRoot Elkies28.K28Z045.datum092.translatedRoot Elkies28.K28Z045.datum093.translatedRoot
    Elkies28.K28Z045.datum091.exponent Elkies28.K28Z045.datum092.exponent Elkies28.K28Z045.datum093.exponent
    Elkies28.K28Z045.datum091.root Elkies28.K28Z045.datum092.root Elkies28.K28Z045.datum093.root
    92508 92509 92510
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum091 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum091 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum091 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92508, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum092 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum092 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum092 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92509, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum093 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum093 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum093 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92510, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149082) =
      [(92508, 2), (92509, 2), (92510, 2)])

/-- Fully split scalar CSR row 149083, above 1196521. -/
theorem row_149083 : ordinaryPi (FullData.A.row (149083 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1196521) := ⟨Elkies28.K28Z045.datum102.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149083 : Fin 149155) 1196521
    Elkies28.K28Z045.datum102.translatedRoot Elkies28.K28Z045.datum103.translatedRoot Elkies28.K28Z045.datum104.translatedRoot
    Elkies28.K28Z045.datum102.exponent Elkies28.K28Z045.datum103.exponent Elkies28.K28Z045.datum104.exponent
    Elkies28.K28Z045.datum102.root Elkies28.K28Z045.datum103.root Elkies28.K28Z045.datum104.root
    92519 92520 92521
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum102 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum102 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum102 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92519, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum103 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum103 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum103 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92520, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum104 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum104 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum104 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92521, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149083) =
      [(92519, 2), (92520, 2), (92521, 2)])

/-- Fully split scalar CSR row 149084, above 1196731. -/
theorem row_149084 : ordinaryPi (FullData.A.row (149084 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1196731) := ⟨Elkies28.K28Z045.datum113.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149084 : Fin 149155) 1196731
    Elkies28.K28Z045.datum113.translatedRoot Elkies28.K28Z045.datum114.translatedRoot Elkies28.K28Z045.datum115.translatedRoot
    Elkies28.K28Z045.datum113.exponent Elkies28.K28Z045.datum114.exponent Elkies28.K28Z045.datum115.exponent
    Elkies28.K28Z045.datum113.root Elkies28.K28Z045.datum114.root Elkies28.K28Z045.datum115.root
    92530 92531 92532
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum113 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum113 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum113 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92530, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum114 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum114 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum114 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92531, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum115 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum115 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum115 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92532, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149084) =
      [(92530, 2), (92531, 2), (92532, 2)])

/-- Fully split scalar CSR row 149085, above 1196869. -/
theorem row_149085 : ordinaryPi (FullData.A.row (149085 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1196869) := ⟨Elkies28.K28Z045.datum122.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149085 : Fin 149155) 1196869
    Elkies28.K28Z045.datum122.translatedRoot Elkies28.K28Z045.datum123.translatedRoot Elkies28.K28Z045.datum124.translatedRoot
    Elkies28.K28Z045.datum122.exponent Elkies28.K28Z045.datum123.exponent Elkies28.K28Z045.datum124.exponent
    Elkies28.K28Z045.datum122.root Elkies28.K28Z045.datum123.root Elkies28.K28Z045.datum124.root
    92539 92540 92541
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum122 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum122 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum122 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92539, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum123 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum123 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum123 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92540, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum124 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum124 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum124 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92541, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149085) =
      [(92539, 2), (92540, 2), (92541, 2)])

/-- Fully split scalar CSR row 149086, above 1196927. -/
theorem row_149086 : ordinaryPi (FullData.A.row (149086 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1196927) := ⟨Elkies28.K28Z045.datum128.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149086 : Fin 149155) 1196927
    Elkies28.K28Z045.datum128.translatedRoot Elkies28.K28Z045.datum129.translatedRoot Elkies28.K28Z045.datum130.translatedRoot
    Elkies28.K28Z045.datum128.exponent Elkies28.K28Z045.datum129.exponent Elkies28.K28Z045.datum130.exponent
    Elkies28.K28Z045.datum128.root Elkies28.K28Z045.datum129.root Elkies28.K28Z045.datum130.root
    92545 92546 92547
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum128 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum128 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum128 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92545, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum129 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum129 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum129 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92546, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum130 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum130 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum130 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92547, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149086) =
      [(92545, 2), (92546, 2), (92547, 2)])

/-- Fully split scalar CSR row 149087, above 1197059. -/
theorem row_149087 : ordinaryPi (FullData.A.row (149087 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1197059) := ⟨Elkies28.K28Z045.datum136.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149087 : Fin 149155) 1197059
    Elkies28.K28Z045.datum136.translatedRoot Elkies28.K28Z045.datum137.translatedRoot Elkies28.K28Z045.datum138.translatedRoot
    Elkies28.K28Z045.datum136.exponent Elkies28.K28Z045.datum137.exponent Elkies28.K28Z045.datum138.exponent
    Elkies28.K28Z045.datum136.root Elkies28.K28Z045.datum137.root Elkies28.K28Z045.datum138.root
    92553 92554 92555
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum136 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum136 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum136 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92553, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum137 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum137 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum137 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92554, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum138 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum138 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum138 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92555, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149087) =
      [(92553, 2), (92554, 2), (92555, 2)])

/-- Fully split scalar CSR row 149088, above 1197121. -/
theorem row_149088 : ordinaryPi (FullData.A.row (149088 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1197121) := ⟨Elkies28.K28Z045.datum142.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149088 : Fin 149155) 1197121
    Elkies28.K28Z045.datum142.translatedRoot Elkies28.K28Z045.datum143.translatedRoot Elkies28.K28Z045.datum144.translatedRoot
    Elkies28.K28Z045.datum142.exponent Elkies28.K28Z045.datum143.exponent Elkies28.K28Z045.datum144.exponent
    Elkies28.K28Z045.datum142.root Elkies28.K28Z045.datum143.root Elkies28.K28Z045.datum144.root
    92559 92560 92561
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum142 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum142 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum142 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92559, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum143 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum143 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum143 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92560, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum144 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum144 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum144 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92561, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149088) =
      [(92559, 2), (92560, 2), (92561, 2)])

/-- Fully split scalar CSR row 149089, above 1197181. -/
theorem row_149089 : ordinaryPi (FullData.A.row (149089 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1197181) := ⟨Elkies28.K28Z045.datum146.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149089 : Fin 149155) 1197181
    Elkies28.K28Z045.datum146.translatedRoot Elkies28.K28Z045.datum147.translatedRoot Elkies28.K28Z045.datum148.translatedRoot
    Elkies28.K28Z045.datum146.exponent Elkies28.K28Z045.datum147.exponent Elkies28.K28Z045.datum148.exponent
    Elkies28.K28Z045.datum146.root Elkies28.K28Z045.datum147.root Elkies28.K28Z045.datum148.root
    92563 92564 92565
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum146 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum146 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum146 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92563, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum147 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum147 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum147 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92564, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum148 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum148 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum148 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92565, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149089) =
      [(92563, 2), (92564, 2), (92565, 2)])

/-- Fully split scalar CSR row 149090, above 1197269. -/
theorem row_149090 : ordinaryPi (FullData.A.row (149090 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1197269) := ⟨Elkies28.K28Z045.datum155.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149090 : Fin 149155) 1197269
    Elkies28.K28Z045.datum155.translatedRoot Elkies28.K28Z045.datum156.translatedRoot Elkies28.K28Z045.datum157.translatedRoot
    Elkies28.K28Z045.datum155.exponent Elkies28.K28Z045.datum156.exponent Elkies28.K28Z045.datum157.exponent
    Elkies28.K28Z045.datum155.root Elkies28.K28Z045.datum156.root Elkies28.K28Z045.datum157.root
    92572 92573 92574
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum155 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum155 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum155 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92572, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum156 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum156 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum156 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92573, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum157 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum157 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum157 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92574, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149090) =
      [(92572, 2), (92573, 2), (92574, 2)])

/-- Fully split scalar CSR row 149091, above 1197347. -/
theorem row_149091 : ordinaryPi (FullData.A.row (149091 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1197347) := ⟨Elkies28.K28Z045.datum161.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149091 : Fin 149155) 1197347
    Elkies28.K28Z045.datum161.translatedRoot Elkies28.K28Z045.datum162.translatedRoot Elkies28.K28Z045.datum163.translatedRoot
    Elkies28.K28Z045.datum161.exponent Elkies28.K28Z045.datum162.exponent Elkies28.K28Z045.datum163.exponent
    Elkies28.K28Z045.datum161.root Elkies28.K28Z045.datum162.root Elkies28.K28Z045.datum163.root
    92578 92579 92580
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum161 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum161 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum161 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92578, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum162 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum162 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum162 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92579, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum163 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum163 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum163 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92580, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149091) =
      [(92578, 2), (92579, 2), (92580, 2)])

/-- Fully split scalar CSR row 149092, above 1197367. -/
theorem row_149092 : ordinaryPi (FullData.A.row (149092 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1197367) := ⟨Elkies28.K28Z045.datum166.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149092 : Fin 149155) 1197367
    Elkies28.K28Z045.datum166.translatedRoot Elkies28.K28Z045.datum167.translatedRoot Elkies28.K28Z045.datum168.translatedRoot
    Elkies28.K28Z045.datum166.exponent Elkies28.K28Z045.datum167.exponent Elkies28.K28Z045.datum168.exponent
    Elkies28.K28Z045.datum166.root Elkies28.K28Z045.datum167.root Elkies28.K28Z045.datum168.root
    92583 92584 92585
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum166 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum166 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum166 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92583, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum167 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum167 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum167 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92584, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum168 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum168 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum168 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92585, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149092) =
      [(92583, 2), (92584, 2), (92585, 2)])

/-- Fully split scalar CSR row 149093, above 1197451. -/
theorem row_149093 : ordinaryPi (FullData.A.row (149093 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1197451) := ⟨Elkies28.K28Z045.datum171.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149093 : Fin 149155) 1197451
    Elkies28.K28Z045.datum171.translatedRoot Elkies28.K28Z045.datum172.translatedRoot Elkies28.K28Z045.datum173.translatedRoot
    Elkies28.K28Z045.datum171.exponent Elkies28.K28Z045.datum172.exponent Elkies28.K28Z045.datum173.exponent
    Elkies28.K28Z045.datum171.root Elkies28.K28Z045.datum172.root Elkies28.K28Z045.datum173.root
    92588 92589 92590
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum171 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum171 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum171 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92588, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum172 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum172 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum172 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92589, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum173 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum173 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum173 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92590, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149093) =
      [(92588, 2), (92589, 2), (92590, 2)])

/-- Fully split scalar CSR row 149094, above 1197617. -/
theorem row_149094 : ordinaryPi (FullData.A.row (149094 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1197617) := ⟨Elkies28.K28Z045.datum178.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149094 : Fin 149155) 1197617
    Elkies28.K28Z045.datum178.translatedRoot Elkies28.K28Z045.datum179.translatedRoot Elkies28.K28Z045.datum180.translatedRoot
    Elkies28.K28Z045.datum178.exponent Elkies28.K28Z045.datum179.exponent Elkies28.K28Z045.datum180.exponent
    Elkies28.K28Z045.datum178.root Elkies28.K28Z045.datum179.root Elkies28.K28Z045.datum180.root
    92595 92596 92597
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum178 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum178 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum178 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92595, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum179 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum179 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum179 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92596, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum180 ∈ Elkies28.K28C462.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum180 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum180 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92597, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149094) =
      [(92595, 2), (92596, 2), (92597, 2)])

/-- Fully split scalar CSR row 149095, above 1197829. -/
theorem row_149095 : ordinaryPi (FullData.A.row (149095 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1197829) := ⟨Elkies28.K28Z045.datum187.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149095 : Fin 149155) 1197829
    Elkies28.K28Z045.datum187.translatedRoot Elkies28.K28Z045.datum188.translatedRoot Elkies28.K28Z045.datum189.translatedRoot
    Elkies28.K28Z045.datum187.exponent Elkies28.K28Z045.datum188.exponent Elkies28.K28Z045.datum189.exponent
    Elkies28.K28Z045.datum187.root Elkies28.K28Z045.datum188.root Elkies28.K28Z045.datum189.root
    92604 92605 92606
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum187 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum187 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum187 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92604, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum188 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum188 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum188 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum189 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum189 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum189 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92606, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149095) =
      [(92604, 2), (92605, 2), (92606, 2)])

/-- Fully split scalar CSR row 149096, above 1197881. -/
theorem row_149096 : ordinaryPi (FullData.A.row (149096 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1197881) := ⟨Elkies28.K28Z045.datum190.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149096 : Fin 149155) 1197881
    Elkies28.K28Z045.datum190.translatedRoot Elkies28.K28Z045.datum191.translatedRoot Elkies28.K28Z045.datum192.translatedRoot
    Elkies28.K28Z045.datum190.exponent Elkies28.K28Z045.datum191.exponent Elkies28.K28Z045.datum192.exponent
    Elkies28.K28Z045.datum190.root Elkies28.K28Z045.datum191.root Elkies28.K28Z045.datum192.root
    92607 92608 92609
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum190 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum190 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum190 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92607, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum191 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum191 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum191 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92608, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum192 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum192 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum192 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92609, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149096) =
      [(92607, 2), (92608, 2), (92609, 2)])

/-- Fully split scalar CSR row 149097, above 1197923. -/
theorem row_149097 : ordinaryPi (FullData.A.row (149097 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1197923) := ⟨Elkies28.K28Z045.datum195.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149097 : Fin 149155) 1197923
    Elkies28.K28Z045.datum195.translatedRoot Elkies28.K28Z045.datum196.translatedRoot Elkies28.K28Z045.datum197.translatedRoot
    Elkies28.K28Z045.datum195.exponent Elkies28.K28Z045.datum196.exponent Elkies28.K28Z045.datum197.exponent
    Elkies28.K28Z045.datum195.root Elkies28.K28Z045.datum196.root Elkies28.K28Z045.datum197.root
    92612 92613 92614
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum195 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum195 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum195 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92612, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum196 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum196 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum196 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92613, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum197 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum197 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum197 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92614, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149097) =
      [(92612, 2), (92613, 2), (92614, 2)])

/-- Fully split scalar CSR row 149098, above 1197947. -/
theorem row_149098 : ordinaryPi (FullData.A.row (149098 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1197947) := ⟨Elkies28.K28Z045.datum199.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149098 : Fin 149155) 1197947
    Elkies28.K28Z045.datum199.translatedRoot Elkies28.K28Z045.datum200.translatedRoot Elkies28.K28Z045.datum201.translatedRoot
    Elkies28.K28Z045.datum199.exponent Elkies28.K28Z045.datum200.exponent Elkies28.K28Z045.datum201.exponent
    Elkies28.K28Z045.datum199.root Elkies28.K28Z045.datum200.root Elkies28.K28Z045.datum201.root
    92616 92617 92618
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum199 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum199 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum199 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92616, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum200 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum200 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum200 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92617, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum201 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum201 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum201 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92618, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149098) =
      [(92616, 2), (92617, 2), (92618, 2)])

/-- Fully split scalar CSR row 149099, above 1198063. -/
theorem row_149099 : ordinaryPi (FullData.A.row (149099 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1198063) := ⟨Elkies28.K28Z045.datum206.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149099 : Fin 149155) 1198063
    Elkies28.K28Z045.datum206.translatedRoot Elkies28.K28Z045.datum207.translatedRoot Elkies28.K28Z045.datum208.translatedRoot
    Elkies28.K28Z045.datum206.exponent Elkies28.K28Z045.datum207.exponent Elkies28.K28Z045.datum208.exponent
    Elkies28.K28Z045.datum206.root Elkies28.K28Z045.datum207.root Elkies28.K28Z045.datum208.root
    92623 92624 92625
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum206 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum206 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum206 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92623, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum207 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum207 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum207 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92624, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum208 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum208 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum208 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92625, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149099) =
      [(92623, 2), (92624, 2), (92625, 2)])

/-- Fully split scalar CSR row 149100, above 1198201. -/
theorem row_149100 : ordinaryPi (FullData.A.row (149100 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1198201) := ⟨Elkies28.K28Z045.datum214.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149100 : Fin 149155) 1198201
    Elkies28.K28Z045.datum214.translatedRoot Elkies28.K28Z045.datum215.translatedRoot Elkies28.K28Z045.datum216.translatedRoot
    Elkies28.K28Z045.datum214.exponent Elkies28.K28Z045.datum215.exponent Elkies28.K28Z045.datum216.exponent
    Elkies28.K28Z045.datum214.root Elkies28.K28Z045.datum215.root Elkies28.K28Z045.datum216.root
    92631 92632 92633
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum214 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum214 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum214 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92631, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum215 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum215 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum215 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92632, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum216 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum216 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum216 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92633, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149100) =
      [(92631, 2), (92632, 2), (92633, 2)])

/-- Fully split scalar CSR row 149101, above 1198229. -/
theorem row_149101 : ordinaryPi (FullData.A.row (149101 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1198229) := ⟨Elkies28.K28Z045.datum218.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149101 : Fin 149155) 1198229
    Elkies28.K28Z045.datum218.translatedRoot Elkies28.K28Z045.datum219.translatedRoot Elkies28.K28Z045.datum220.translatedRoot
    Elkies28.K28Z045.datum218.exponent Elkies28.K28Z045.datum219.exponent Elkies28.K28Z045.datum220.exponent
    Elkies28.K28Z045.datum218.root Elkies28.K28Z045.datum219.root Elkies28.K28Z045.datum220.root
    92635 92636 92637
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum218 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum218 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum218 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92635, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum219 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum219 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum219 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92636, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum220 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum220 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum220 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92637, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149101) =
      [(92635, 2), (92636, 2), (92637, 2)])

/-- Fully split scalar CSR row 149102, above 1198343. -/
theorem row_149102 : ordinaryPi (FullData.A.row (149102 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1198343) := ⟨Elkies28.K28Z045.datum227.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149102 : Fin 149155) 1198343
    Elkies28.K28Z045.datum227.translatedRoot Elkies28.K28Z045.datum228.translatedRoot Elkies28.K28Z045.datum229.translatedRoot
    Elkies28.K28Z045.datum227.exponent Elkies28.K28Z045.datum228.exponent Elkies28.K28Z045.datum229.exponent
    Elkies28.K28Z045.datum227.root Elkies28.K28Z045.datum228.root Elkies28.K28Z045.datum229.root
    92644 92645 92646
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum227 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum227 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum227 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92644, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum228 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum228 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum228 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92645, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum229 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum229 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum229 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92646, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149102) =
      [(92644, 2), (92645, 2), (92646, 2)])

/-- Fully split scalar CSR row 149103, above 1198447. -/
theorem row_149103 : ordinaryPi (FullData.A.row (149103 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1198447) := ⟨Elkies28.K28Z045.datum233.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149103 : Fin 149155) 1198447
    Elkies28.K28Z045.datum233.translatedRoot Elkies28.K28Z045.datum234.translatedRoot Elkies28.K28Z045.datum235.translatedRoot
    Elkies28.K28Z045.datum233.exponent Elkies28.K28Z045.datum234.exponent Elkies28.K28Z045.datum235.exponent
    Elkies28.K28Z045.datum233.root Elkies28.K28Z045.datum234.root Elkies28.K28Z045.datum235.root
    92650 92651 92652
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum233 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum233 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum233 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92650, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum234 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum234 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum234 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92651, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum235 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum235 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum235 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92652, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149103) =
      [(92650, 2), (92651, 2), (92652, 2)])

/-- Fully split scalar CSR row 149104, above 1198481. -/
theorem row_149104 : ordinaryPi (FullData.A.row (149104 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1198481) := ⟨Elkies28.K28Z045.datum236.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149104 : Fin 149155) 1198481
    Elkies28.K28Z045.datum236.translatedRoot Elkies28.K28Z045.datum237.translatedRoot Elkies28.K28Z045.datum238.translatedRoot
    Elkies28.K28Z045.datum236.exponent Elkies28.K28Z045.datum237.exponent Elkies28.K28Z045.datum238.exponent
    Elkies28.K28Z045.datum236.root Elkies28.K28Z045.datum237.root Elkies28.K28Z045.datum238.root
    92653 92654 92655
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum236 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum236 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum236 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92653, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum237 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum237 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum237 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92654, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum238 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum238 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum238 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92655, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149104) =
      [(92653, 2), (92654, 2), (92655, 2)])

/-- Fully split scalar CSR row 149105, above 1198669. -/
theorem row_149105 : ordinaryPi (FullData.A.row (149105 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1198669) := ⟨Elkies28.K28Z045.datum246.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149105 : Fin 149155) 1198669
    Elkies28.K28Z045.datum246.translatedRoot Elkies28.K28Z045.datum247.translatedRoot Elkies28.K28Z045.datum248.translatedRoot
    Elkies28.K28Z045.datum246.exponent Elkies28.K28Z045.datum247.exponent Elkies28.K28Z045.datum248.exponent
    Elkies28.K28Z045.datum246.root Elkies28.K28Z045.datum247.root Elkies28.K28Z045.datum248.root
    92663 92664 92665
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum246 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum246 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum246 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92663, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum247 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum247 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum247 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92664, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum248 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum248 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum248 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92665, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149105) =
      [(92663, 2), (92664, 2), (92665, 2)])

/-- Fully split scalar CSR row 149106, above 1198811. -/
theorem row_149106 : ordinaryPi (FullData.A.row (149106 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1198811) := ⟨Elkies28.K28Z045.datum252.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149106 : Fin 149155) 1198811
    Elkies28.K28Z045.datum252.translatedRoot Elkies28.K28Z045.datum253.translatedRoot Elkies28.K28Z045.datum254.translatedRoot
    Elkies28.K28Z045.datum252.exponent Elkies28.K28Z045.datum253.exponent Elkies28.K28Z045.datum254.exponent
    Elkies28.K28Z045.datum252.root Elkies28.K28Z045.datum253.root Elkies28.K28Z045.datum254.root
    92669 92670 92671
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum252 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum252 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum252 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92669, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum253 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum253 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum253 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92670, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum254 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum254 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum254 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92671, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149106) =
      [(92669, 2), (92670, 2), (92671, 2)])

/-- Fully split scalar CSR row 149107, above 1198979. -/
theorem row_149107 : ordinaryPi (FullData.A.row (149107 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1198979) := ⟨Elkies28.K28Z045.datum260.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149107 : Fin 149155) 1198979
    Elkies28.K28Z045.datum260.translatedRoot Elkies28.K28Z045.datum261.translatedRoot Elkies28.K28Z045.datum262.translatedRoot
    Elkies28.K28Z045.datum260.exponent Elkies28.K28Z045.datum261.exponent Elkies28.K28Z045.datum262.exponent
    Elkies28.K28Z045.datum260.root Elkies28.K28Z045.datum261.root Elkies28.K28Z045.datum262.root
    92677 92678 92679
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum260 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum260 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum260 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92677, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum261 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum261 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum261 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92678, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum262 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum262 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum262 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92679, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149107) =
      [(92677, 2), (92678, 2), (92679, 2)])

/-- Fully split scalar CSR row 149108, above 1199047. -/
theorem row_149108 : ordinaryPi (FullData.A.row (149108 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1199047) := ⟨Elkies28.K28Z045.datum266.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149108 : Fin 149155) 1199047
    Elkies28.K28Z045.datum266.translatedRoot Elkies28.K28Z045.datum267.translatedRoot Elkies28.K28Z045.datum268.translatedRoot
    Elkies28.K28Z045.datum266.exponent Elkies28.K28Z045.datum267.exponent Elkies28.K28Z045.datum268.exponent
    Elkies28.K28Z045.datum266.root Elkies28.K28Z045.datum267.root Elkies28.K28Z045.datum268.root
    92683 92684 92685
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum266 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum266 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum266 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92683, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum267 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum267 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum267 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92684, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum268 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum268 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum268 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92685, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149108) =
      [(92683, 2), (92684, 2), (92685, 2)])

/-- Fully split scalar CSR row 149109, above 1199083. -/
theorem row_149109 : ordinaryPi (FullData.A.row (149109 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1199083) := ⟨Elkies28.K28Z045.datum269.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149109 : Fin 149155) 1199083
    Elkies28.K28Z045.datum269.translatedRoot Elkies28.K28Z045.datum270.translatedRoot Elkies28.K28Z045.datum271.translatedRoot
    Elkies28.K28Z045.datum269.exponent Elkies28.K28Z045.datum270.exponent Elkies28.K28Z045.datum271.exponent
    Elkies28.K28Z045.datum269.root Elkies28.K28Z045.datum270.root Elkies28.K28Z045.datum271.root
    92686 92687 92688
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum269 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum269 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum269 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92686, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum270 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum270 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum270 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92687, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum271 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum271 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum271 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92688, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149109) =
      [(92686, 2), (92687, 2), (92688, 2)])

/-- Fully split scalar CSR row 149110, above 1199117. -/
theorem row_149110 : ordinaryPi (FullData.A.row (149110 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1199117) := ⟨Elkies28.K28Z045.datum274.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149110 : Fin 149155) 1199117
    Elkies28.K28Z045.datum274.translatedRoot Elkies28.K28Z045.datum275.translatedRoot Elkies28.K28Z045.datum276.translatedRoot
    Elkies28.K28Z045.datum274.exponent Elkies28.K28Z045.datum275.exponent Elkies28.K28Z045.datum276.exponent
    Elkies28.K28Z045.datum274.root Elkies28.K28Z045.datum275.root Elkies28.K28Z045.datum276.root
    92691 92692 92693
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum274 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum274 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum274 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92691, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum275 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum275 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum275 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92692, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum276 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum276 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum276 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92693, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149110) =
      [(92691, 2), (92692, 2), (92693, 2)])

/-- Fully split scalar CSR row 149111, above 1199123. -/
theorem row_149111 : ordinaryPi (FullData.A.row (149111 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1199123) := ⟨Elkies28.K28Z045.datum277.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149111 : Fin 149155) 1199123
    Elkies28.K28Z045.datum277.translatedRoot Elkies28.K28Z045.datum278.translatedRoot Elkies28.K28Z045.datum279.translatedRoot
    Elkies28.K28Z045.datum277.exponent Elkies28.K28Z045.datum278.exponent Elkies28.K28Z045.datum279.exponent
    Elkies28.K28Z045.datum277.root Elkies28.K28Z045.datum278.root Elkies28.K28Z045.datum279.root
    92694 92695 92696
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum277 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum277 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum277 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92694, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum278 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum278 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum278 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92695, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum279 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum279 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum279 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92696, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149111) =
      [(92694, 2), (92695, 2), (92696, 2)])

/-- Fully split scalar CSR row 149112, above 1199491. -/
theorem row_149112 : ordinaryPi (FullData.A.row (149112 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1199491) := ⟨Elkies28.K28Z045.datum294.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149112 : Fin 149155) 1199491
    Elkies28.K28Z045.datum294.translatedRoot Elkies28.K28Z045.datum295.translatedRoot Elkies28.K28Z045.datum296.translatedRoot
    Elkies28.K28Z045.datum294.exponent Elkies28.K28Z045.datum295.exponent Elkies28.K28Z045.datum296.exponent
    Elkies28.K28Z045.datum294.root Elkies28.K28Z045.datum295.root Elkies28.K28Z045.datum296.root
    92711 92712 92713
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum294 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum294 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum294 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92711, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum295 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum295 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum295 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92712, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum296 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum296 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum296 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92713, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149112) =
      [(92711, 2), (92712, 2), (92713, 2)])

/-- Fully split scalar CSR row 149113, above 1199591. -/
theorem row_149113 : ordinaryPi (FullData.A.row (149113 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1199591) := ⟨Elkies28.K28Z045.datum301.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149113 : Fin 149155) 1199591
    Elkies28.K28Z045.datum301.translatedRoot Elkies28.K28Z045.datum302.translatedRoot Elkies28.K28Z045.datum303.translatedRoot
    Elkies28.K28Z045.datum301.exponent Elkies28.K28Z045.datum302.exponent Elkies28.K28Z045.datum303.exponent
    Elkies28.K28Z045.datum301.root Elkies28.K28Z045.datum302.root Elkies28.K28Z045.datum303.root
    92718 92719 92720
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum301 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum301 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum301 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92718, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum302 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum302 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum302 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92719, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum303 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum303 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum303 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92720, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149113) =
      [(92718, 2), (92719, 2), (92720, 2)])

/-- Fully split scalar CSR row 149114, above 1199699. -/
theorem row_149114 : ordinaryPi (FullData.A.row (149114 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1199699) := ⟨Elkies28.K28Z045.datum309.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149114 : Fin 149155) 1199699
    Elkies28.K28Z045.datum309.translatedRoot Elkies28.K28Z045.datum310.translatedRoot Elkies28.K28Z045.datum311.translatedRoot
    Elkies28.K28Z045.datum309.exponent Elkies28.K28Z045.datum310.exponent Elkies28.K28Z045.datum311.exponent
    Elkies28.K28Z045.datum309.root Elkies28.K28Z045.datum310.root Elkies28.K28Z045.datum311.root
    92726 92727 92728
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum309 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum309 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum309 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92726, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum310 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum310 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum310 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92727, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum311 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum311 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum311 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92728, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149114) =
      [(92726, 2), (92727, 2), (92728, 2)])

/-- Fully split scalar CSR row 149115, above 1199789. -/
theorem row_149115 : ordinaryPi (FullData.A.row (149115 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1199789) := ⟨Elkies28.K28Z045.datum315.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149115 : Fin 149155) 1199789
    Elkies28.K28Z045.datum315.translatedRoot Elkies28.K28Z045.datum316.translatedRoot Elkies28.K28Z045.datum317.translatedRoot
    Elkies28.K28Z045.datum315.exponent Elkies28.K28Z045.datum316.exponent Elkies28.K28Z045.datum317.exponent
    Elkies28.K28Z045.datum315.root Elkies28.K28Z045.datum316.root Elkies28.K28Z045.datum317.root
    92732 92733 92734
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum315 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum315 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum315 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92732, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum316 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum316 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum316 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92733, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum317 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum317 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum317 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92734, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149115) =
      [(92732, 2), (92733, 2), (92734, 2)])

/-- Fully split scalar CSR row 149116, above 1199923. -/
theorem row_149116 : ordinaryPi (FullData.A.row (149116 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1199923) := ⟨Elkies28.K28Z045.datum323.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149116 : Fin 149155) 1199923
    Elkies28.K28Z045.datum323.translatedRoot Elkies28.K28Z045.datum324.translatedRoot Elkies28.K28Z045.datum325.translatedRoot
    Elkies28.K28Z045.datum323.exponent Elkies28.K28Z045.datum324.exponent Elkies28.K28Z045.datum325.exponent
    Elkies28.K28Z045.datum323.root Elkies28.K28Z045.datum324.root Elkies28.K28Z045.datum325.root
    92740 92741 92742
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum323 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum323 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum323 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92740, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum324 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum324 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum324 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92741, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum325 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum325 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum325 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92742, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149116) =
      [(92740, 2), (92741, 2), (92742, 2)])

/-- Fully split scalar CSR row 149117, above 1200007. -/
theorem row_149117 : ordinaryPi (FullData.A.row (149117 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1200007) := ⟨Elkies28.K28Z045.datum330.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149117 : Fin 149155) 1200007
    Elkies28.K28Z045.datum330.translatedRoot Elkies28.K28Z045.datum331.translatedRoot Elkies28.K28Z045.datum332.translatedRoot
    Elkies28.K28Z045.datum330.exponent Elkies28.K28Z045.datum331.exponent Elkies28.K28Z045.datum332.exponent
    Elkies28.K28Z045.datum330.root Elkies28.K28Z045.datum331.root Elkies28.K28Z045.datum332.root
    92747 92748 92749
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum330 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum330 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum330 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92747, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum331 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum331 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum331 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92748, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum332 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum332 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum332 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92749, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149117) =
      [(92747, 2), (92748, 2), (92749, 2)])

/-- Fully split scalar CSR row 149118, above 1200307. -/
theorem row_149118 : ordinaryPi (FullData.A.row (149118 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1200307) := ⟨Elkies28.K28Z045.datum339.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149118 : Fin 149155) 1200307
    Elkies28.K28Z045.datum339.translatedRoot Elkies28.K28Z045.datum340.translatedRoot Elkies28.K28Z045.datum341.translatedRoot
    Elkies28.K28Z045.datum339.exponent Elkies28.K28Z045.datum340.exponent Elkies28.K28Z045.datum341.exponent
    Elkies28.K28Z045.datum339.root Elkies28.K28Z045.datum340.root Elkies28.K28Z045.datum341.root
    92756 92757 92758
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum339 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum339 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum339 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92756, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum340 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum340 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum340 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92757, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum341 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum341 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum341 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92758, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149118) =
      [(92756, 2), (92757, 2), (92758, 2)])

/-- Fully split scalar CSR row 149119, above 1200313. -/
theorem row_149119 : ordinaryPi (FullData.A.row (149119 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1200313) := ⟨Elkies28.K28Z045.datum342.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149119 : Fin 149155) 1200313
    Elkies28.K28Z045.datum342.translatedRoot Elkies28.K28Z045.datum343.translatedRoot Elkies28.K28Z045.datum344.translatedRoot
    Elkies28.K28Z045.datum342.exponent Elkies28.K28Z045.datum343.exponent Elkies28.K28Z045.datum344.exponent
    Elkies28.K28Z045.datum342.root Elkies28.K28Z045.datum343.root Elkies28.K28Z045.datum344.root
    92759 92760 92761
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum342 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum342 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum342 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92759, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum343 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum343 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum343 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92760, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum344 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum344 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum344 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92761, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149119) =
      [(92759, 2), (92760, 2), (92761, 2)])

/-- Fully split scalar CSR row 149120, above 1200361. -/
theorem row_149120 : ordinaryPi (FullData.A.row (149120 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1200361) := ⟨Elkies28.K28Z045.datum346.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149120 : Fin 149155) 1200361
    Elkies28.K28Z045.datum346.translatedRoot Elkies28.K28Z045.datum347.translatedRoot Elkies28.K28Z045.datum348.translatedRoot
    Elkies28.K28Z045.datum346.exponent Elkies28.K28Z045.datum347.exponent Elkies28.K28Z045.datum348.exponent
    Elkies28.K28Z045.datum346.root Elkies28.K28Z045.datum347.root Elkies28.K28Z045.datum348.root
    92763 92764 92765
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum346 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum346 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum346 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92763, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum347 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum347 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum347 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92764, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum348 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum348 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum348 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92765, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149120) =
      [(92763, 2), (92764, 2), (92765, 2)])

/-- Fully split scalar CSR row 149121, above 1200377. -/
theorem row_149121 : ordinaryPi (FullData.A.row (149121 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1200377) := ⟨Elkies28.K28Z045.datum349.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149121 : Fin 149155) 1200377
    Elkies28.K28Z045.datum349.translatedRoot Elkies28.K28Z045.datum350.translatedRoot Elkies28.K28Z045.datum351.translatedRoot
    Elkies28.K28Z045.datum349.exponent Elkies28.K28Z045.datum350.exponent Elkies28.K28Z045.datum351.exponent
    Elkies28.K28Z045.datum349.root Elkies28.K28Z045.datum350.root Elkies28.K28Z045.datum351.root
    92766 92767 92768
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum349 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum349 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum349 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92766, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum350 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum350 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum350 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92767, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum351 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum351 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum351 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92768, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149121) =
      [(92766, 2), (92767, 2), (92768, 2)])

/-- Fully split scalar CSR row 149122, above 1200383. -/
theorem row_149122 : ordinaryPi (FullData.A.row (149122 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1200383) := ⟨Elkies28.K28Z045.datum352.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149122 : Fin 149155) 1200383
    Elkies28.K28Z045.datum352.translatedRoot Elkies28.K28Z045.datum353.translatedRoot Elkies28.K28Z045.datum354.translatedRoot
    Elkies28.K28Z045.datum352.exponent Elkies28.K28Z045.datum353.exponent Elkies28.K28Z045.datum354.exponent
    Elkies28.K28Z045.datum352.root Elkies28.K28Z045.datum353.root Elkies28.K28Z045.datum354.root
    92769 92770 92771
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum352 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum352 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum352 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92769, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum353 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum353 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum353 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92770, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum354 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum354 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum354 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92771, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149122) =
      [(92769, 2), (92770, 2), (92771, 2)])

/-- Fully split scalar CSR row 149123, above 1200509. -/
theorem row_149123 : ordinaryPi (FullData.A.row (149123 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1200509) := ⟨Elkies28.K28Z045.datum357.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149123 : Fin 149155) 1200509
    Elkies28.K28Z045.datum357.translatedRoot Elkies28.K28Z045.datum358.translatedRoot Elkies28.K28Z045.datum359.translatedRoot
    Elkies28.K28Z045.datum357.exponent Elkies28.K28Z045.datum358.exponent Elkies28.K28Z045.datum359.exponent
    Elkies28.K28Z045.datum357.root Elkies28.K28Z045.datum358.root Elkies28.K28Z045.datum359.root
    92774 92775 92776
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum357 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum357 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum357 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92774, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum358 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum358 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum358 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92775, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum359 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum359 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum359 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92776, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149123) =
      [(92774, 2), (92775, 2), (92776, 2)])

/-- Fully split scalar CSR row 149124, above 1200611. -/
theorem row_149124 : ordinaryPi (FullData.A.row (149124 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1200611) := ⟨Elkies28.K28Z045.datum362.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149124 : Fin 149155) 1200611
    Elkies28.K28Z045.datum362.translatedRoot Elkies28.K28Z045.datum363.translatedRoot Elkies28.K28Z045.datum364.translatedRoot
    Elkies28.K28Z045.datum362.exponent Elkies28.K28Z045.datum363.exponent Elkies28.K28Z045.datum364.exponent
    Elkies28.K28Z045.datum362.root Elkies28.K28Z045.datum363.root Elkies28.K28Z045.datum364.root
    92779 92780 92781
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum362 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum362 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum362 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92779, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum363 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum363 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum363 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum364 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum364 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum364 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92781, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149124) =
      [(92779, 2), (92780, 2), (92781, 2)])

/-- Fully split scalar CSR row 149125, above 1200739. -/
theorem row_149125 : ordinaryPi (FullData.A.row (149125 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1200739) := ⟨Elkies28.K28Z045.datum369.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149125 : Fin 149155) 1200739
    Elkies28.K28Z045.datum369.translatedRoot Elkies28.K28Z045.datum370.translatedRoot Elkies28.K28Z045.datum371.translatedRoot
    Elkies28.K28Z045.datum369.exponent Elkies28.K28Z045.datum370.exponent Elkies28.K28Z045.datum371.exponent
    Elkies28.K28Z045.datum369.root Elkies28.K28Z045.datum370.root Elkies28.K28Z045.datum371.root
    92786 92787 92788
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum369 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum369 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum369 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92786, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum370 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum370 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum370 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92787, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum371 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum371 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum371 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92788, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149125) =
      [(92786, 2), (92787, 2), (92788, 2)])

/-- Fully split scalar CSR row 149126, above 1200799. -/
theorem row_149126 : ordinaryPi (FullData.A.row (149126 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1200799) := ⟨Elkies28.K28Z045.datum374.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149126 : Fin 149155) 1200799
    Elkies28.K28Z045.datum374.translatedRoot Elkies28.K28Z045.datum375.translatedRoot Elkies28.K28Z045.datum376.translatedRoot
    Elkies28.K28Z045.datum374.exponent Elkies28.K28Z045.datum375.exponent Elkies28.K28Z045.datum376.exponent
    Elkies28.K28Z045.datum374.root Elkies28.K28Z045.datum375.root Elkies28.K28Z045.datum376.root
    92791 92792 92793
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum374 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum374 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum374 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92791, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum375 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum375 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum375 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92792, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum376 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum376 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum376 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92793, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149126) =
      [(92791, 2), (92792, 2), (92793, 2)])

/-- Fully split scalar CSR row 149127, above 1200833. -/
theorem row_149127 : ordinaryPi (FullData.A.row (149127 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1200833) := ⟨Elkies28.K28Z045.datum379.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149127 : Fin 149155) 1200833
    Elkies28.K28Z045.datum379.translatedRoot Elkies28.K28Z045.datum380.translatedRoot Elkies28.K28Z045.datum381.translatedRoot
    Elkies28.K28Z045.datum379.exponent Elkies28.K28Z045.datum380.exponent Elkies28.K28Z045.datum381.exponent
    Elkies28.K28Z045.datum379.root Elkies28.K28Z045.datum380.root Elkies28.K28Z045.datum381.root
    92796 92797 92798
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum379 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum379 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum379 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92796, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum380 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum380 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum380 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92797, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum381 ∈ Elkies28.K28C463.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum381 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum381 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92798, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149127) =
      [(92796, 2), (92797, 2), (92798, 2)])

/-- Fully split scalar CSR row 149128, above 1201003. -/
theorem row_149128 : ordinaryPi (FullData.A.row (149128 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1201003) := ⟨Elkies28.K28Z045.datum389.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149128 : Fin 149155) 1201003
    Elkies28.K28Z045.datum389.translatedRoot Elkies28.K28Z045.datum390.translatedRoot Elkies28.K28Z045.datum391.translatedRoot
    Elkies28.K28Z045.datum389.exponent Elkies28.K28Z045.datum390.exponent Elkies28.K28Z045.datum391.exponent
    Elkies28.K28Z045.datum389.root Elkies28.K28Z045.datum390.root Elkies28.K28Z045.datum391.root
    92806 92807 92808
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum389 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum389 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum389 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92806, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum390 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum390 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum390 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92807, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum391 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum391 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum391 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92808, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149128) =
      [(92806, 2), (92807, 2), (92808, 2)])

/-- Fully split scalar CSR row 149129, above 1201049. -/
theorem row_149129 : ordinaryPi (FullData.A.row (149129 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1201049) := ⟨Elkies28.K28Z045.datum396.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149129 : Fin 149155) 1201049
    Elkies28.K28Z045.datum396.translatedRoot Elkies28.K28Z045.datum397.translatedRoot Elkies28.K28Z045.datum398.translatedRoot
    Elkies28.K28Z045.datum396.exponent Elkies28.K28Z045.datum397.exponent Elkies28.K28Z045.datum398.exponent
    Elkies28.K28Z045.datum396.root Elkies28.K28Z045.datum397.root Elkies28.K28Z045.datum398.root
    92813 92814 92815
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum396 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum396 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum396 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92813, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum397 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum397 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum397 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92814, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum398 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum398 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum398 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92815, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149129) =
      [(92813, 2), (92814, 2), (92815, 2)])

/-- Fully split scalar CSR row 149130, above 1201073. -/
theorem row_149130 : ordinaryPi (FullData.A.row (149130 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1201073) := ⟨Elkies28.K28Z045.datum400.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149130 : Fin 149155) 1201073
    Elkies28.K28Z045.datum400.translatedRoot Elkies28.K28Z045.datum401.translatedRoot Elkies28.K28Z045.datum402.translatedRoot
    Elkies28.K28Z045.datum400.exponent Elkies28.K28Z045.datum401.exponent Elkies28.K28Z045.datum402.exponent
    Elkies28.K28Z045.datum400.root Elkies28.K28Z045.datum401.root Elkies28.K28Z045.datum402.root
    92817 92818 92819
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum400 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum400 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum400 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum400 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum400 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92817, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum401 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum401 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum401 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum401 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum401 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92818, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum402 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum402 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum402 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum402 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum402 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92819, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149130) =
      [(92817, 2), (92818, 2), (92819, 2)])

/-- Fully split scalar CSR row 149131, above 1201183. -/
theorem row_149131 : ordinaryPi (FullData.A.row (149131 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1201183) := ⟨Elkies28.K28Z045.datum409.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149131 : Fin 149155) 1201183
    Elkies28.K28Z045.datum409.translatedRoot Elkies28.K28Z045.datum410.translatedRoot Elkies28.K28Z045.datum411.translatedRoot
    Elkies28.K28Z045.datum409.exponent Elkies28.K28Z045.datum410.exponent Elkies28.K28Z045.datum411.exponent
    Elkies28.K28Z045.datum409.root Elkies28.K28Z045.datum410.root Elkies28.K28Z045.datum411.root
    92826 92827 92828
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum409 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum409 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum409 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum409 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum409 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92826, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum410 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum410 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum410 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum410 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum410 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92827, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum411 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum411 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum411 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum411 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum411 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92828, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149131) =
      [(92826, 2), (92827, 2), (92828, 2)])

/-- Fully split scalar CSR row 149132, above 1201201. -/
theorem row_149132 : ordinaryPi (FullData.A.row (149132 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1201201) := ⟨Elkies28.K28Z045.datum412.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149132 : Fin 149155) 1201201
    Elkies28.K28Z045.datum412.translatedRoot Elkies28.K28Z045.datum413.translatedRoot Elkies28.K28Z045.datum414.translatedRoot
    Elkies28.K28Z045.datum412.exponent Elkies28.K28Z045.datum413.exponent Elkies28.K28Z045.datum414.exponent
    Elkies28.K28Z045.datum412.root Elkies28.K28Z045.datum413.root Elkies28.K28Z045.datum414.root
    92829 92830 92831
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum412 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum412 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum412 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum412 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum412 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92829, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum413 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum413 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum413 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum413 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum413 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92830, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum414 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum414 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum414 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum414 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum414 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92831, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149132) =
      [(92829, 2), (92830, 2), (92831, 2)])

/-- Fully split scalar CSR row 149133, above 1201217. -/
theorem row_149133 : ordinaryPi (FullData.A.row (149133 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1201217) := ⟨Elkies28.K28Z045.datum415.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149133 : Fin 149155) 1201217
    Elkies28.K28Z045.datum415.translatedRoot Elkies28.K28Z045.datum416.translatedRoot Elkies28.K28Z045.datum417.translatedRoot
    Elkies28.K28Z045.datum415.exponent Elkies28.K28Z045.datum416.exponent Elkies28.K28Z045.datum417.exponent
    Elkies28.K28Z045.datum415.root Elkies28.K28Z045.datum416.root Elkies28.K28Z045.datum417.root
    92832 92833 92834
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum415 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum415 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum415 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum415 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum415 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92832, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum416 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum416 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum416 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum416 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum416 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum417 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum417 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum417 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum417 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum417 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92834, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149133) =
      [(92832, 2), (92833, 2), (92834, 2)])

/-- Fully split scalar CSR row 149134, above 1201229. -/
theorem row_149134 : ordinaryPi (FullData.A.row (149134 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1201229) := ⟨Elkies28.K28Z045.datum418.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149134 : Fin 149155) 1201229
    Elkies28.K28Z045.datum418.translatedRoot Elkies28.K28Z045.datum419.translatedRoot Elkies28.K28Z045.datum420.translatedRoot
    Elkies28.K28Z045.datum418.exponent Elkies28.K28Z045.datum419.exponent Elkies28.K28Z045.datum420.exponent
    Elkies28.K28Z045.datum418.root Elkies28.K28Z045.datum419.root Elkies28.K28Z045.datum420.root
    92835 92836 92837
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum418 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum418 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum418 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum418 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum418 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92835, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum419 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum419 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum419 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum419 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum419 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92836, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum420 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum420 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum420 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum420 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum420 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92837, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149134) =
      [(92835, 2), (92836, 2), (92837, 2)])

/-- Fully split scalar CSR row 149135, above 1201241. -/
theorem row_149135 : ordinaryPi (FullData.A.row (149135 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1201241) := ⟨Elkies28.K28Z045.datum421.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149135 : Fin 149155) 1201241
    Elkies28.K28Z045.datum421.translatedRoot Elkies28.K28Z045.datum422.translatedRoot Elkies28.K28Z045.datum423.translatedRoot
    Elkies28.K28Z045.datum421.exponent Elkies28.K28Z045.datum422.exponent Elkies28.K28Z045.datum423.exponent
    Elkies28.K28Z045.datum421.root Elkies28.K28Z045.datum422.root Elkies28.K28Z045.datum423.root
    92838 92839 92840
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum421 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum421 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum421 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum421 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum421 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92838, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum422 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum422 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum422 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum422 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum422 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92839, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum423 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum423 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum423 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum423 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum423 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92840, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149135) =
      [(92838, 2), (92839, 2), (92840, 2)])

/-- Fully split scalar CSR row 149136, above 1201261. -/
theorem row_149136 : ordinaryPi (FullData.A.row (149136 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1201261) := ⟨Elkies28.K28Z045.datum425.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149136 : Fin 149155) 1201261
    Elkies28.K28Z045.datum425.translatedRoot Elkies28.K28Z045.datum426.translatedRoot Elkies28.K28Z045.datum427.translatedRoot
    Elkies28.K28Z045.datum425.exponent Elkies28.K28Z045.datum426.exponent Elkies28.K28Z045.datum427.exponent
    Elkies28.K28Z045.datum425.root Elkies28.K28Z045.datum426.root Elkies28.K28Z045.datum427.root
    92842 92843 92844
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum425 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum425 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum425 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum425 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum425 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92842, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum426 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum426 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum426 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum426 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum426 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92843, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum427 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum427 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum427 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum427 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum427 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92844, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149136) =
      [(92842, 2), (92843, 2), (92844, 2)])

/-- Fully split scalar CSR row 149137, above 1201283. -/
theorem row_149137 : ordinaryPi (FullData.A.row (149137 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1201283) := ⟨Elkies28.K28Z045.datum428.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149137 : Fin 149155) 1201283
    Elkies28.K28Z045.datum428.translatedRoot Elkies28.K28Z045.datum429.translatedRoot Elkies28.K28Z045.datum430.translatedRoot
    Elkies28.K28Z045.datum428.exponent Elkies28.K28Z045.datum429.exponent Elkies28.K28Z045.datum430.exponent
    Elkies28.K28Z045.datum428.root Elkies28.K28Z045.datum429.root Elkies28.K28Z045.datum430.root
    92845 92846 92847
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum428 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum428 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum428 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum428 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum428 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92845, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum429 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum429 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum429 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum429 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum429 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92846, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum430 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum430 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum430 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum430 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum430 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92847, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149137) =
      [(92845, 2), (92846, 2), (92847, 2)])

/-- Fully split scalar CSR row 149138, above 1201307. -/
theorem row_149138 : ordinaryPi (FullData.A.row (149138 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1201307) := ⟨Elkies28.K28Z045.datum431.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149138 : Fin 149155) 1201307
    Elkies28.K28Z045.datum431.translatedRoot Elkies28.K28Z045.datum432.translatedRoot Elkies28.K28Z045.datum433.translatedRoot
    Elkies28.K28Z045.datum431.exponent Elkies28.K28Z045.datum432.exponent Elkies28.K28Z045.datum433.exponent
    Elkies28.K28Z045.datum431.root Elkies28.K28Z045.datum432.root Elkies28.K28Z045.datum433.root
    92848 92849 92850
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum431 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum431 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum431 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum431 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum431 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92848, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum432 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum432 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum432 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum432 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum432 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum433 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum433 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum433 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum433 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum433 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92850, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149138) =
      [(92848, 2), (92849, 2), (92850, 2)])

/-- Fully split scalar CSR row 149139, above 1201381. -/
theorem row_149139 : ordinaryPi (FullData.A.row (149139 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1201381) := ⟨Elkies28.K28Z045.datum437.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149139 : Fin 149155) 1201381
    Elkies28.K28Z045.datum437.translatedRoot Elkies28.K28Z045.datum438.translatedRoot Elkies28.K28Z045.datum439.translatedRoot
    Elkies28.K28Z045.datum437.exponent Elkies28.K28Z045.datum438.exponent Elkies28.K28Z045.datum439.exponent
    Elkies28.K28Z045.datum437.root Elkies28.K28Z045.datum438.root Elkies28.K28Z045.datum439.root
    92854 92855 92856
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum437 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum437 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum437 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum437 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum437 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92854, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum438 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum438 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum438 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum438 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum438 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92855, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum439 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum439 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum439 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum439 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum439 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92856, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149139) =
      [(92854, 2), (92855, 2), (92856, 2)])

/-- Fully split scalar CSR row 149140, above 1201469. -/
theorem row_149140 : ordinaryPi (FullData.A.row (149140 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1201469) := ⟨Elkies28.K28Z045.datum441.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149140 : Fin 149155) 1201469
    Elkies28.K28Z045.datum441.translatedRoot Elkies28.K28Z045.datum442.translatedRoot Elkies28.K28Z045.datum443.translatedRoot
    Elkies28.K28Z045.datum441.exponent Elkies28.K28Z045.datum442.exponent Elkies28.K28Z045.datum443.exponent
    Elkies28.K28Z045.datum441.root Elkies28.K28Z045.datum442.root Elkies28.K28Z045.datum443.root
    92858 92859 92860
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum441 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum441 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum441 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum441 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum441 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum442 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum442 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum442 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum442 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum442 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92859, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum443 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum443 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum443 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum443 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum443 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92860, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149140) =
      [(92858, 2), (92859, 2), (92860, 2)])

/-- Fully split scalar CSR row 149141, above 1201489. -/
theorem row_149141 : ordinaryPi (FullData.A.row (149141 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1201489) := ⟨Elkies28.K28Z045.datum444.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149141 : Fin 149155) 1201489
    Elkies28.K28Z045.datum444.translatedRoot Elkies28.K28Z045.datum445.translatedRoot Elkies28.K28Z045.datum446.translatedRoot
    Elkies28.K28Z045.datum444.exponent Elkies28.K28Z045.datum445.exponent Elkies28.K28Z045.datum446.exponent
    Elkies28.K28Z045.datum444.root Elkies28.K28Z045.datum445.root Elkies28.K28Z045.datum446.root
    92861 92862 92863
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum444 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum444 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum444 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum444 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum444 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92861, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum445 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum445 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum445 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum445 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum445 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92862, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum446 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum446 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum446 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum446 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum446 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92863, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149141) =
      [(92861, 2), (92862, 2), (92863, 2)])

/-- Fully split scalar CSR row 149142, above 1201583. -/
theorem row_149142 : ordinaryPi (FullData.A.row (149142 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1201583) := ⟨Elkies28.K28Z045.datum452.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149142 : Fin 149155) 1201583
    Elkies28.K28Z045.datum452.translatedRoot Elkies28.K28Z045.datum453.translatedRoot Elkies28.K28Z045.datum454.translatedRoot
    Elkies28.K28Z045.datum452.exponent Elkies28.K28Z045.datum453.exponent Elkies28.K28Z045.datum454.exponent
    Elkies28.K28Z045.datum452.root Elkies28.K28Z045.datum453.root Elkies28.K28Z045.datum454.root
    92869 92870 92871
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum452 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum452 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum452 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum452 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum452 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92869, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum453 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum453 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum453 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum453 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum453 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92870, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum454 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum454 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum454 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum454 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum454 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92871, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149142) =
      [(92869, 2), (92870, 2), (92871, 2)])

/-- Fully split scalar CSR row 149143, above 1201703. -/
theorem row_149143 : ordinaryPi (FullData.A.row (149143 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1201703) := ⟨Elkies28.K28Z045.datum458.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149143 : Fin 149155) 1201703
    Elkies28.K28Z045.datum458.translatedRoot Elkies28.K28Z045.datum459.translatedRoot Elkies28.K28Z045.datum460.translatedRoot
    Elkies28.K28Z045.datum458.exponent Elkies28.K28Z045.datum459.exponent Elkies28.K28Z045.datum460.exponent
    Elkies28.K28Z045.datum458.root Elkies28.K28Z045.datum459.root Elkies28.K28Z045.datum460.root
    92875 92876 92877
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum458 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum458 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum458 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum458 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum458 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92875, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum459 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum459 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum459 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum459 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum459 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92876, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum460 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum460 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum460 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum460 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum460 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92877, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149143) =
      [(92875, 2), (92876, 2), (92877, 2)])

/-- Fully split scalar CSR row 149144, above 1201919. -/
theorem row_149144 : ordinaryPi (FullData.A.row (149144 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1201919) := ⟨Elkies28.K28Z045.datum465.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149144 : Fin 149155) 1201919
    Elkies28.K28Z045.datum465.translatedRoot Elkies28.K28Z045.datum466.translatedRoot Elkies28.K28Z045.datum467.translatedRoot
    Elkies28.K28Z045.datum465.exponent Elkies28.K28Z045.datum466.exponent Elkies28.K28Z045.datum467.exponent
    Elkies28.K28Z045.datum465.root Elkies28.K28Z045.datum466.root Elkies28.K28Z045.datum467.root
    92882 92883 92884
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum465 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum465 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum465 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum465 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum465 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92882, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum466 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum466 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum466 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum466 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum466 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92883, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum467 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum467 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum467 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum467 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum467 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92884, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149144) =
      [(92882, 2), (92883, 2), (92884, 2)])

/-- Fully split scalar CSR row 149145, above 1202027. -/
theorem row_149145 : ordinaryPi (FullData.A.row (149145 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1202027) := ⟨Elkies28.K28Z045.datum470.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149145 : Fin 149155) 1202027
    Elkies28.K28Z045.datum470.translatedRoot Elkies28.K28Z045.datum471.translatedRoot Elkies28.K28Z045.datum472.translatedRoot
    Elkies28.K28Z045.datum470.exponent Elkies28.K28Z045.datum471.exponent Elkies28.K28Z045.datum472.exponent
    Elkies28.K28Z045.datum470.root Elkies28.K28Z045.datum471.root Elkies28.K28Z045.datum472.root
    92887 92888 92889
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum470 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum470 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum470 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum470 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum470 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92887, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum471 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum471 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum471 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum471 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum471 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92888, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum472 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum472 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum472 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum472 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum472 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92889, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149145) =
      [(92887, 2), (92888, 2), (92889, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
