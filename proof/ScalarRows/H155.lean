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
/-- Fully split scalar CSR row 149146, above 1202081. -/
theorem row_149146 : ordinaryPi (FullData.A.row (149146 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1202081) := ⟨Elkies28.K28Z045.datum476.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149146 : Fin 149155) 1202081
    Elkies28.K28Z045.datum476.translatedRoot Elkies28.K28Z045.datum477.translatedRoot Elkies28.K28Z045.datum478.translatedRoot
    Elkies28.K28Z045.datum476.exponent Elkies28.K28Z045.datum477.exponent Elkies28.K28Z045.datum478.exponent
    Elkies28.K28Z045.datum476.root Elkies28.K28Z045.datum477.root Elkies28.K28Z045.datum478.root
    92893 92894 92895
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum476 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum476 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum476 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum476 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum476 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92893, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum477 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum477 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum477 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum477 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum477 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92894, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum478 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum478 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum478 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum478 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum478 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92895, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149146) =
      [(92893, 2), (92894, 2), (92895, 2)])

/-- Fully split scalar CSR row 149147, above 1202099. -/
theorem row_149147 : ordinaryPi (FullData.A.row (149147 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1202099) := ⟨Elkies28.K28Z045.datum479.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149147 : Fin 149155) 1202099
    Elkies28.K28Z045.datum479.translatedRoot Elkies28.K28Z045.datum480.translatedRoot Elkies28.K28Z045.datum481.translatedRoot
    Elkies28.K28Z045.datum479.exponent Elkies28.K28Z045.datum480.exponent Elkies28.K28Z045.datum481.exponent
    Elkies28.K28Z045.datum479.root Elkies28.K28Z045.datum480.root Elkies28.K28Z045.datum481.root
    92896 92897 92898
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum479 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum479 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum479 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum479 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum479 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92896, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum480 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum480 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum480 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum480 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum480 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92897, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum481 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum481 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum481 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum481 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum481 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92898, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149147) =
      [(92896, 2), (92897, 2), (92898, 2)])

/-- Fully split scalar CSR row 149148, above 1202329. -/
theorem row_149148 : ordinaryPi (FullData.A.row (149148 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1202329) := ⟨Elkies28.K28Z045.datum496.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149148 : Fin 149155) 1202329
    Elkies28.K28Z045.datum496.translatedRoot Elkies28.K28Z045.datum497.translatedRoot Elkies28.K28Z045.datum498.translatedRoot
    Elkies28.K28Z045.datum496.exponent Elkies28.K28Z045.datum497.exponent Elkies28.K28Z045.datum498.exponent
    Elkies28.K28Z045.datum496.root Elkies28.K28Z045.datum497.root Elkies28.K28Z045.datum498.root
    92913 92914 92915
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum496 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum496 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum496 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum496 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum496 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92913, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum497 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum497 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum497 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum497 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum497 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92914, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum498 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum498 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum498 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum498 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum498 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92915, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149148) =
      [(92913, 2), (92914, 2), (92915, 2)])

/-- Fully split scalar CSR row 149149, above 1202429. -/
theorem row_149149 : ordinaryPi (FullData.A.row (149149 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1202429) := ⟨Elkies28.K28Z045.datum502.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149149 : Fin 149155) 1202429
    Elkies28.K28Z045.datum502.translatedRoot Elkies28.K28Z045.datum503.translatedRoot Elkies28.K28Z045.datum504.translatedRoot
    Elkies28.K28Z045.datum502.exponent Elkies28.K28Z045.datum503.exponent Elkies28.K28Z045.datum504.exponent
    Elkies28.K28Z045.datum502.root Elkies28.K28Z045.datum503.root Elkies28.K28Z045.datum504.root
    92919 92920 92921
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum502 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum502 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum502 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum502 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum502 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92919, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum503 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum503 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum503 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum503 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum503 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92920, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum504 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum504 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum504 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum504 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum504 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92921, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149149) =
      [(92919, 2), (92920, 2), (92921, 2)])

/-- Fully split scalar CSR row 149150, above 1202483. -/
theorem row_149150 : ordinaryPi (FullData.A.row (149150 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1202483) := ⟨Elkies28.K28Z045.datum510.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149150 : Fin 149155) 1202483
    Elkies28.K28Z045.datum510.translatedRoot Elkies28.K28Z045.datum511.translatedRoot Elkies28.K28Z045.datum512.translatedRoot
    Elkies28.K28Z045.datum510.exponent Elkies28.K28Z045.datum511.exponent Elkies28.K28Z045.datum512.exponent
    Elkies28.K28Z045.datum510.root Elkies28.K28Z045.datum511.root Elkies28.K28Z045.datum512.root
    92927 92928 92929
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum510 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum510 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum510 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum510 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum510 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92927, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum511 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum511 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum511 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum511 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum511 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92928, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum512 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum512 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum512 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum512 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum512 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92929, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149150) =
      [(92927, 2), (92928, 2), (92929, 2)])

/-- Fully split scalar CSR row 149151, above 1202561. -/
theorem row_149151 : ordinaryPi (FullData.A.row (149151 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1202561) := ⟨Elkies28.K28Z045.datum516.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149151 : Fin 149155) 1202561
    Elkies28.K28Z045.datum516.translatedRoot Elkies28.K28Z045.datum517.translatedRoot Elkies28.K28Z045.datum518.translatedRoot
    Elkies28.K28Z045.datum516.exponent Elkies28.K28Z045.datum517.exponent Elkies28.K28Z045.datum518.exponent
    Elkies28.K28Z045.datum516.root Elkies28.K28Z045.datum517.root Elkies28.K28Z045.datum518.root
    92933 92934 92935
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum516 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum516 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum516 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum516 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum516 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92933, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum517 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum517 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum517 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum517 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum517 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum518 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum518 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum518 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum518 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum518 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92935, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149151) =
      [(92933, 2), (92934, 2), (92935, 2)])

/-- Fully split scalar CSR row 149152, above 1202569. -/
theorem row_149152 : ordinaryPi (FullData.A.row (149152 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1202569) := ⟨Elkies28.K28Z045.datum519.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149152 : Fin 149155) 1202569
    Elkies28.K28Z045.datum519.translatedRoot Elkies28.K28Z045.datum520.translatedRoot Elkies28.K28Z045.datum521.translatedRoot
    Elkies28.K28Z045.datum519.exponent Elkies28.K28Z045.datum520.exponent Elkies28.K28Z045.datum521.exponent
    Elkies28.K28Z045.datum519.root Elkies28.K28Z045.datum520.root Elkies28.K28Z045.datum521.root
    92936 92937 92938
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum519 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum519 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum519 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum519 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum519 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92936, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum520 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum520 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum520 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum520 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum520 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92937, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum521 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum521 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum521 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum521 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum521 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92938, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149152) =
      [(92936, 2), (92937, 2), (92938, 2)])

/-- Fully split scalar CSR row 149153, above 1202603. -/
theorem row_149153 : ordinaryPi (FullData.A.row (149153 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1202603) := ⟨Elkies28.K28Z045.datum522.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149153 : Fin 149155) 1202603
    Elkies28.K28Z045.datum522.translatedRoot Elkies28.K28Z045.datum523.translatedRoot Elkies28.K28Z045.datum524.translatedRoot
    Elkies28.K28Z045.datum522.exponent Elkies28.K28Z045.datum523.exponent Elkies28.K28Z045.datum524.exponent
    Elkies28.K28Z045.datum522.root Elkies28.K28Z045.datum523.root Elkies28.K28Z045.datum524.root
    92939 92940 92941
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum522 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum522 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum522 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum522 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum522 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92939, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum523 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum523 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum523 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum523 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum523 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92940, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum524 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum524 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum524 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum524 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum524 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92941, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149153) =
      [(92939, 2), (92940, 2), (92941, 2)])

/-- Fully split scalar CSR row 149154, above 1202629. -/
theorem row_149154 : ordinaryPi (FullData.A.row (149154 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1202629) := ⟨Elkies28.K28Z045.datum525.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149154 : Fin 149155) 1202629
    Elkies28.K28Z045.datum525.translatedRoot Elkies28.K28Z045.datum526.translatedRoot Elkies28.K28Z045.datum527.translatedRoot
    Elkies28.K28Z045.datum525.exponent Elkies28.K28Z045.datum526.exponent Elkies28.K28Z045.datum527.exponent
    Elkies28.K28Z045.datum525.root Elkies28.K28Z045.datum526.root Elkies28.K28Z045.datum527.root
    92942 92943 92944
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum525 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum525 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum525 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum525 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum525 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92942, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum526 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum526 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum526 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum526 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum526 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92943, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum527 ∈ Elkies28.K28C464.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum527 ∈ Elkies28.K28T00N058.rawData := by
        rw [Elkies28.K28T00N058.rawData]
        simp only [List.mem_append]
        exact Or.inl (hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum527 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum527 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum527 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92944, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149154) =
      [(92942, 2), (92943, 2), (92944, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
