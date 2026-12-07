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
/-- Fully split scalar CSR row 145446, above 894613. -/
theorem row_145446 : ordinaryPi (FullData.A.row (145446 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 894613) := ⟨Elkies28.K28Z023.datum346.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145446 : Fin 149155) 894613
    Elkies28.K28Z023.datum346.translatedRoot Elkies28.K28Z023.datum347.translatedRoot Elkies28.K28Z023.datum348.translatedRoot
    Elkies28.K28Z023.datum346.exponent Elkies28.K28Z023.datum347.exponent Elkies28.K28Z023.datum348.exponent
    Elkies28.K28Z023.datum346.root Elkies28.K28Z023.datum347.root Elkies28.K28Z023.datum348.root
    70763 70764 70765
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum346 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum346 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum346 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70763, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum347 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum347 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum347 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70764, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum348 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum348 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum348 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70765, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145446) =
      [(70763, 2), (70764, 2), (70765, 2)])

/-- Fully split scalar CSR row 145447, above 894749. -/
theorem row_145447 : ordinaryPi (FullData.A.row (145447 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 894749) := ⟨Elkies28.K28Z023.datum352.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145447 : Fin 149155) 894749
    Elkies28.K28Z023.datum352.translatedRoot Elkies28.K28Z023.datum353.translatedRoot Elkies28.K28Z023.datum354.translatedRoot
    Elkies28.K28Z023.datum352.exponent Elkies28.K28Z023.datum353.exponent Elkies28.K28Z023.datum354.exponent
    Elkies28.K28Z023.datum352.root Elkies28.K28Z023.datum353.root Elkies28.K28Z023.datum354.root
    70769 70770 70771
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum352 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum352 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum352 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70769, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum353 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum353 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum353 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70770, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum354 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum354 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum354 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70771, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145447) =
      [(70769, 2), (70770, 2), (70771, 2)])

/-- Fully split scalar CSR row 145448, above 894779. -/
theorem row_145448 : ordinaryPi (FullData.A.row (145448 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 894779) := ⟨Elkies28.K28Z023.datum356.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145448 : Fin 149155) 894779
    Elkies28.K28Z023.datum356.translatedRoot Elkies28.K28Z023.datum357.translatedRoot Elkies28.K28Z023.datum358.translatedRoot
    Elkies28.K28Z023.datum356.exponent Elkies28.K28Z023.datum357.exponent Elkies28.K28Z023.datum358.exponent
    Elkies28.K28Z023.datum356.root Elkies28.K28Z023.datum357.root Elkies28.K28Z023.datum358.root
    70773 70774 70775
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum356 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum356 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum356 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70773, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum357 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum357 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum357 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70774, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum358 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum358 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum358 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70775, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145448) =
      [(70773, 2), (70774, 2), (70775, 2)])

/-- Fully split scalar CSR row 145449, above 894869. -/
theorem row_145449 : ordinaryPi (FullData.A.row (145449 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 894869) := ⟨Elkies28.K28Z023.datum360.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145449 : Fin 149155) 894869
    Elkies28.K28Z023.datum360.translatedRoot Elkies28.K28Z023.datum361.translatedRoot Elkies28.K28Z023.datum362.translatedRoot
    Elkies28.K28Z023.datum360.exponent Elkies28.K28Z023.datum361.exponent Elkies28.K28Z023.datum362.exponent
    Elkies28.K28Z023.datum360.root Elkies28.K28Z023.datum361.root Elkies28.K28Z023.datum362.root
    70777 70778 70779
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum360 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum360 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum360 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70777, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum361 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum361 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum361 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70778, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum362 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum362 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum362 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70779, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145449) =
      [(70777, 2), (70778, 2), (70779, 2)])

/-- Fully split scalar CSR row 145450, above 895157. -/
theorem row_145450 : ordinaryPi (FullData.A.row (145450 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 895157) := ⟨Elkies28.K28Z023.datum373.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145450 : Fin 149155) 895157
    Elkies28.K28Z023.datum373.translatedRoot Elkies28.K28Z023.datum374.translatedRoot Elkies28.K28Z023.datum375.translatedRoot
    Elkies28.K28Z023.datum373.exponent Elkies28.K28Z023.datum374.exponent Elkies28.K28Z023.datum375.exponent
    Elkies28.K28Z023.datum373.root Elkies28.K28Z023.datum374.root Elkies28.K28Z023.datum375.root
    70790 70791 70792
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum373 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum373 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum373 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70790, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum374 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum374 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum374 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70791, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum375 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum375 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum375 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70792, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145450) =
      [(70790, 2), (70791, 2), (70792, 2)])

/-- Fully split scalar CSR row 145451, above 895159. -/
theorem row_145451 : ordinaryPi (FullData.A.row (145451 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 895159) := ⟨Elkies28.K28Z023.datum376.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145451 : Fin 149155) 895159
    Elkies28.K28Z023.datum376.translatedRoot Elkies28.K28Z023.datum377.translatedRoot Elkies28.K28Z023.datum378.translatedRoot
    Elkies28.K28Z023.datum376.exponent Elkies28.K28Z023.datum377.exponent Elkies28.K28Z023.datum378.exponent
    Elkies28.K28Z023.datum376.root Elkies28.K28Z023.datum377.root Elkies28.K28Z023.datum378.root
    70793 70794 70795
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum376 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum376 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum376 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70793, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum377 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum377 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum377 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70794, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum378 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum378 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum378 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70795, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145451) =
      [(70793, 2), (70794, 2), (70795, 2)])

/-- Fully split scalar CSR row 145452, above 895211. -/
theorem row_145452 : ordinaryPi (FullData.A.row (145452 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 895211) := ⟨Elkies28.K28Z023.datum379.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145452 : Fin 149155) 895211
    Elkies28.K28Z023.datum379.translatedRoot Elkies28.K28Z023.datum380.translatedRoot Elkies28.K28Z023.datum381.translatedRoot
    Elkies28.K28Z023.datum379.exponent Elkies28.K28Z023.datum380.exponent Elkies28.K28Z023.datum381.exponent
    Elkies28.K28Z023.datum379.root Elkies28.K28Z023.datum380.root Elkies28.K28Z023.datum381.root
    70796 70797 70798
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum379 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum379 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum379 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70796, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum380 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum380 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum380 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70797, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum381 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum381 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum381 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70798, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145452) =
      [(70796, 2), (70797, 2), (70798, 2)])

/-- Fully split scalar CSR row 145453, above 895283. -/
theorem row_145453 : ordinaryPi (FullData.A.row (145453 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 895283) := ⟨Elkies28.K28Z023.datum384.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145453 : Fin 149155) 895283
    Elkies28.K28Z023.datum384.translatedRoot Elkies28.K28Z023.datum385.translatedRoot Elkies28.K28Z023.datum386.translatedRoot
    Elkies28.K28Z023.datum384.exponent Elkies28.K28Z023.datum385.exponent Elkies28.K28Z023.datum386.exponent
    Elkies28.K28Z023.datum384.root Elkies28.K28Z023.datum385.root Elkies28.K28Z023.datum386.root
    70801 70802 70803
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum384 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum384 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum384 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70801, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum385 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum385 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum385 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70802, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum386 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum386 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum386 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70803, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145453) =
      [(70801, 2), (70802, 2), (70803, 2)])

/-- Fully split scalar CSR row 145454, above 895309. -/
theorem row_145454 : ordinaryPi (FullData.A.row (145454 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 895309) := ⟨Elkies28.K28Z023.datum387.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145454 : Fin 149155) 895309
    Elkies28.K28Z023.datum387.translatedRoot Elkies28.K28Z023.datum388.translatedRoot Elkies28.K28Z023.datum389.translatedRoot
    Elkies28.K28Z023.datum387.exponent Elkies28.K28Z023.datum388.exponent Elkies28.K28Z023.datum389.exponent
    Elkies28.K28Z023.datum387.root Elkies28.K28Z023.datum388.root Elkies28.K28Z023.datum389.root
    70804 70805 70806
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum387 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum387 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum387 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70804, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum388 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum388 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum388 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70805, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum389 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum389 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum389 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70806, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145454) =
      [(70804, 2), (70805, 2), (70806, 2)])

/-- Fully split scalar CSR row 145455, above 895333. -/
theorem row_145455 : ordinaryPi (FullData.A.row (145455 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 895333) := ⟨Elkies28.K28Z023.datum391.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145455 : Fin 149155) 895333
    Elkies28.K28Z023.datum391.translatedRoot Elkies28.K28Z023.datum392.translatedRoot Elkies28.K28Z023.datum393.translatedRoot
    Elkies28.K28Z023.datum391.exponent Elkies28.K28Z023.datum392.exponent Elkies28.K28Z023.datum393.exponent
    Elkies28.K28Z023.datum391.root Elkies28.K28Z023.datum392.root Elkies28.K28Z023.datum393.root
    70808 70809 70810
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum391 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum391 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum391 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70808, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum392 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum392 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum392 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70809, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum393 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum393 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum393 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70810, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145455) =
      [(70808, 2), (70809, 2), (70810, 2)])

/-- Fully split scalar CSR row 145456, above 895351. -/
theorem row_145456 : ordinaryPi (FullData.A.row (145456 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 895351) := ⟨Elkies28.K28Z023.datum394.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145456 : Fin 149155) 895351
    Elkies28.K28Z023.datum394.translatedRoot Elkies28.K28Z023.datum395.translatedRoot Elkies28.K28Z023.datum396.translatedRoot
    Elkies28.K28Z023.datum394.exponent Elkies28.K28Z023.datum395.exponent Elkies28.K28Z023.datum396.exponent
    Elkies28.K28Z023.datum394.root Elkies28.K28Z023.datum395.root Elkies28.K28Z023.datum396.root
    70811 70812 70813
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum394 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum394 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum394 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70811, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum395 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum395 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum395 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70812, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum396 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum396 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum396 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70813, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145456) =
      [(70811, 2), (70812, 2), (70813, 2)])

/-- Fully split scalar CSR row 145457, above 895357. -/
theorem row_145457 : ordinaryPi (FullData.A.row (145457 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 895357) := ⟨Elkies28.K28Z023.datum397.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145457 : Fin 149155) 895357
    Elkies28.K28Z023.datum397.translatedRoot Elkies28.K28Z023.datum398.translatedRoot Elkies28.K28Z023.datum399.translatedRoot
    Elkies28.K28Z023.datum397.exponent Elkies28.K28Z023.datum398.exponent Elkies28.K28Z023.datum399.exponent
    Elkies28.K28Z023.datum397.root Elkies28.K28Z023.datum398.root Elkies28.K28Z023.datum399.root
    70814 70815 70816
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum397 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum397 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum397 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70814, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum398 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum398 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum398 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70815, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum399 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum399 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum399 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70816, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145457) =
      [(70814, 2), (70815, 2), (70816, 2)])

/-- Fully split scalar CSR row 145458, above 895387. -/
theorem row_145458 : ordinaryPi (FullData.A.row (145458 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 895387) := ⟨Elkies28.K28Z023.datum400.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145458 : Fin 149155) 895387
    Elkies28.K28Z023.datum400.translatedRoot Elkies28.K28Z023.datum401.translatedRoot Elkies28.K28Z023.datum402.translatedRoot
    Elkies28.K28Z023.datum400.exponent Elkies28.K28Z023.datum401.exponent Elkies28.K28Z023.datum402.exponent
    Elkies28.K28Z023.datum400.root Elkies28.K28Z023.datum401.root Elkies28.K28Z023.datum402.root
    70817 70818 70819
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum400 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum400 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum400 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum400 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum400 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70817, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum401 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum401 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum401 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum401 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum401 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70818, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum402 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum402 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum402 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum402 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum402 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70819, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145458) =
      [(70817, 2), (70818, 2), (70819, 2)])

/-- Fully split scalar CSR row 145459, above 895457. -/
theorem row_145459 : ordinaryPi (FullData.A.row (145459 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 895457) := ⟨Elkies28.K28Z023.datum406.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145459 : Fin 149155) 895457
    Elkies28.K28Z023.datum406.translatedRoot Elkies28.K28Z023.datum407.translatedRoot Elkies28.K28Z023.datum408.translatedRoot
    Elkies28.K28Z023.datum406.exponent Elkies28.K28Z023.datum407.exponent Elkies28.K28Z023.datum408.exponent
    Elkies28.K28Z023.datum406.root Elkies28.K28Z023.datum407.root Elkies28.K28Z023.datum408.root
    70823 70824 70825
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum406 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum406 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum406 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum406 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum406 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70823, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum407 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum407 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum407 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum407 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum407 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70824, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum408 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum408 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum408 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum408 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum408 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70825, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145459) =
      [(70823, 2), (70824, 2), (70825, 2)])

/-- Fully split scalar CSR row 145460, above 895463. -/
theorem row_145460 : ordinaryPi (FullData.A.row (145460 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 895463) := ⟨Elkies28.K28Z023.datum409.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145460 : Fin 149155) 895463
    Elkies28.K28Z023.datum409.translatedRoot Elkies28.K28Z023.datum410.translatedRoot Elkies28.K28Z023.datum411.translatedRoot
    Elkies28.K28Z023.datum409.exponent Elkies28.K28Z023.datum410.exponent Elkies28.K28Z023.datum411.exponent
    Elkies28.K28Z023.datum409.root Elkies28.K28Z023.datum410.root Elkies28.K28Z023.datum411.root
    70826 70827 70828
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum409 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum409 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum409 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum409 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum409 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70826, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum410 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum410 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum410 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum410 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum410 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70827, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum411 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum411 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum411 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum411 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum411 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70828, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145460) =
      [(70826, 2), (70827, 2), (70828, 2)])

/-- Fully split scalar CSR row 145461, above 895507. -/
theorem row_145461 : ordinaryPi (FullData.A.row (145461 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 895507) := ⟨Elkies28.K28Z023.datum413.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145461 : Fin 149155) 895507
    Elkies28.K28Z023.datum413.translatedRoot Elkies28.K28Z023.datum414.translatedRoot Elkies28.K28Z023.datum415.translatedRoot
    Elkies28.K28Z023.datum413.exponent Elkies28.K28Z023.datum414.exponent Elkies28.K28Z023.datum415.exponent
    Elkies28.K28Z023.datum413.root Elkies28.K28Z023.datum414.root Elkies28.K28Z023.datum415.root
    70830 70831 70832
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum413 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum413 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum413 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum413 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum413 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70830, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum414 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum414 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum414 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum414 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum414 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70831, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum415 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum415 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum415 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum415 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum415 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70832, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145461) =
      [(70830, 2), (70831, 2), (70832, 2)])

/-- Fully split scalar CSR row 145462, above 895579. -/
theorem row_145462 : ordinaryPi (FullData.A.row (145462 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 895579) := ⟨Elkies28.K28Z023.datum419.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145462 : Fin 149155) 895579
    Elkies28.K28Z023.datum419.translatedRoot Elkies28.K28Z023.datum420.translatedRoot Elkies28.K28Z023.datum421.translatedRoot
    Elkies28.K28Z023.datum419.exponent Elkies28.K28Z023.datum420.exponent Elkies28.K28Z023.datum421.exponent
    Elkies28.K28Z023.datum419.root Elkies28.K28Z023.datum420.root Elkies28.K28Z023.datum421.root
    70836 70837 70838
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum419 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum419 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum419 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum419 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum419 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70836, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum420 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum420 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum420 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum420 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum420 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70837, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum421 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum421 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum421 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum421 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum421 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70838, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145462) =
      [(70836, 2), (70837, 2), (70838, 2)])

/-- Fully split scalar CSR row 145463, above 895649. -/
theorem row_145463 : ordinaryPi (FullData.A.row (145463 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 895649) := ⟨Elkies28.K28Z023.datum424.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145463 : Fin 149155) 895649
    Elkies28.K28Z023.datum424.translatedRoot Elkies28.K28Z023.datum425.translatedRoot Elkies28.K28Z023.datum426.translatedRoot
    Elkies28.K28Z023.datum424.exponent Elkies28.K28Z023.datum425.exponent Elkies28.K28Z023.datum426.exponent
    Elkies28.K28Z023.datum424.root Elkies28.K28Z023.datum425.root Elkies28.K28Z023.datum426.root
    70841 70842 70843
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum424 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum424 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum424 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum424 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum424 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70841, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum425 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum425 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum425 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum425 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum425 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70842, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum426 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum426 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum426 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum426 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum426 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70843, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145463) =
      [(70841, 2), (70842, 2), (70843, 2)])

/-- Fully split scalar CSR row 145464, above 895777. -/
theorem row_145464 : ordinaryPi (FullData.A.row (145464 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 895777) := ⟨Elkies28.K28Z023.datum435.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145464 : Fin 149155) 895777
    Elkies28.K28Z023.datum435.translatedRoot Elkies28.K28Z023.datum436.translatedRoot Elkies28.K28Z023.datum437.translatedRoot
    Elkies28.K28Z023.datum435.exponent Elkies28.K28Z023.datum436.exponent Elkies28.K28Z023.datum437.exponent
    Elkies28.K28Z023.datum435.root Elkies28.K28Z023.datum436.root Elkies28.K28Z023.datum437.root
    70852 70853 70854
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum435 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum435 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum435 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum435 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum435 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70852, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum436 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum436 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum436 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum436 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum436 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70853, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum437 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum437 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum437 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum437 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum437 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70854, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145464) =
      [(70852, 2), (70853, 2), (70854, 2)])

/-- Fully split scalar CSR row 145465, above 895799. -/
theorem row_145465 : ordinaryPi (FullData.A.row (145465 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 895799) := ⟨Elkies28.K28Z023.datum440.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145465 : Fin 149155) 895799
    Elkies28.K28Z023.datum440.translatedRoot Elkies28.K28Z023.datum441.translatedRoot Elkies28.K28Z023.datum442.translatedRoot
    Elkies28.K28Z023.datum440.exponent Elkies28.K28Z023.datum441.exponent Elkies28.K28Z023.datum442.exponent
    Elkies28.K28Z023.datum440.root Elkies28.K28Z023.datum441.root Elkies28.K28Z023.datum442.root
    70857 70858 70859
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum440 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum440 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum440 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum440 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum440 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70857, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum441 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum441 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum441 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum441 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum441 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum442 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum442 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum442 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum442 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum442 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70859, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145465) =
      [(70857, 2), (70858, 2), (70859, 2)])

/-- Fully split scalar CSR row 145466, above 896069. -/
theorem row_145466 : ordinaryPi (FullData.A.row (145466 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 896069) := ⟨Elkies28.K28Z023.datum451.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145466 : Fin 149155) 896069
    Elkies28.K28Z023.datum451.translatedRoot Elkies28.K28Z023.datum452.translatedRoot Elkies28.K28Z023.datum453.translatedRoot
    Elkies28.K28Z023.datum451.exponent Elkies28.K28Z023.datum452.exponent Elkies28.K28Z023.datum453.exponent
    Elkies28.K28Z023.datum451.root Elkies28.K28Z023.datum452.root Elkies28.K28Z023.datum453.root
    70868 70869 70870
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum451 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum451 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum451 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum451 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum451 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70868, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum452 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum452 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum452 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum452 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum452 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70869, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum453 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum453 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum453 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum453 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum453 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70870, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145466) =
      [(70868, 2), (70869, 2), (70870, 2)])

/-- Fully split scalar CSR row 145467, above 896323. -/
theorem row_145467 : ordinaryPi (FullData.A.row (145467 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 896323) := ⟨Elkies28.K28Z023.datum463.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145467 : Fin 149155) 896323
    Elkies28.K28Z023.datum463.translatedRoot Elkies28.K28Z023.datum464.translatedRoot Elkies28.K28Z023.datum465.translatedRoot
    Elkies28.K28Z023.datum463.exponent Elkies28.K28Z023.datum464.exponent Elkies28.K28Z023.datum465.exponent
    Elkies28.K28Z023.datum463.root Elkies28.K28Z023.datum464.root Elkies28.K28Z023.datum465.root
    70880 70881 70882
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum463 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum463 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum463 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum463 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum463 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70880, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum464 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum464 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum464 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum464 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum464 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70881, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum465 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum465 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum465 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum465 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum465 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70882, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145467) =
      [(70880, 2), (70881, 2), (70882, 2)])

/-- Fully split scalar CSR row 145468, above 896341. -/
theorem row_145468 : ordinaryPi (FullData.A.row (145468 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 896341) := ⟨Elkies28.K28Z023.datum466.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145468 : Fin 149155) 896341
    Elkies28.K28Z023.datum466.translatedRoot Elkies28.K28Z023.datum467.translatedRoot Elkies28.K28Z023.datum468.translatedRoot
    Elkies28.K28Z023.datum466.exponent Elkies28.K28Z023.datum467.exponent Elkies28.K28Z023.datum468.exponent
    Elkies28.K28Z023.datum466.root Elkies28.K28Z023.datum467.root Elkies28.K28Z023.datum468.root
    70883 70884 70885
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum466 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum466 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum466 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum466 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum466 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70883, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum467 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum467 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum467 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum467 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum467 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70884, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum468 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum468 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum468 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum468 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum468 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70885, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145468) =
      [(70883, 2), (70884, 2), (70885, 2)])

/-- Fully split scalar CSR row 145469, above 896417. -/
theorem row_145469 : ordinaryPi (FullData.A.row (145469 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 896417) := ⟨Elkies28.K28Z023.datum470.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145469 : Fin 149155) 896417
    Elkies28.K28Z023.datum470.translatedRoot Elkies28.K28Z023.datum471.translatedRoot Elkies28.K28Z023.datum472.translatedRoot
    Elkies28.K28Z023.datum470.exponent Elkies28.K28Z023.datum471.exponent Elkies28.K28Z023.datum472.exponent
    Elkies28.K28Z023.datum470.root Elkies28.K28Z023.datum471.root Elkies28.K28Z023.datum472.root
    70887 70888 70889
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum470 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum470 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum470 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum470 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum470 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70887, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum471 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum471 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum471 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum471 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum471 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70888, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum472 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum472 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum472 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum472 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum472 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70889, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145469) =
      [(70887, 2), (70888, 2), (70889, 2)])

/-- Fully split scalar CSR row 145470, above 896449. -/
theorem row_145470 : ordinaryPi (FullData.A.row (145470 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 896449) := ⟨Elkies28.K28Z023.datum475.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145470 : Fin 149155) 896449
    Elkies28.K28Z023.datum475.translatedRoot Elkies28.K28Z023.datum476.translatedRoot Elkies28.K28Z023.datum477.translatedRoot
    Elkies28.K28Z023.datum475.exponent Elkies28.K28Z023.datum476.exponent Elkies28.K28Z023.datum477.exponent
    Elkies28.K28Z023.datum475.root Elkies28.K28Z023.datum476.root Elkies28.K28Z023.datum477.root
    70892 70893 70894
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum475 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum475 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum475 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum475 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum475 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70892, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum476 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum476 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum476 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum476 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum476 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70893, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum477 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum477 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum477 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum477 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum477 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70894, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145470) =
      [(70892, 2), (70893, 2), (70894, 2)])

/-- Fully split scalar CSR row 145471, above 896453. -/
theorem row_145471 : ordinaryPi (FullData.A.row (145471 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 896453) := ⟨Elkies28.K28Z023.datum478.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145471 : Fin 149155) 896453
    Elkies28.K28Z023.datum478.translatedRoot Elkies28.K28Z023.datum479.translatedRoot Elkies28.K28Z023.datum480.translatedRoot
    Elkies28.K28Z023.datum478.exponent Elkies28.K28Z023.datum479.exponent Elkies28.K28Z023.datum480.exponent
    Elkies28.K28Z023.datum478.root Elkies28.K28Z023.datum479.root Elkies28.K28Z023.datum480.root
    70895 70896 70897
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum478 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum478 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum478 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum478 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum478 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70895, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum479 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum479 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum479 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum479 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum479 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70896, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum480 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum480 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum480 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum480 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum480 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70897, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145471) =
      [(70895, 2), (70896, 2), (70897, 2)])

/-- Fully split scalar CSR row 145472, above 896479. -/
theorem row_145472 : ordinaryPi (FullData.A.row (145472 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 896479) := ⟨Elkies28.K28Z023.datum481.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145472 : Fin 149155) 896479
    Elkies28.K28Z023.datum481.translatedRoot Elkies28.K28Z023.datum482.translatedRoot Elkies28.K28Z023.datum483.translatedRoot
    Elkies28.K28Z023.datum481.exponent Elkies28.K28Z023.datum482.exponent Elkies28.K28Z023.datum483.exponent
    Elkies28.K28Z023.datum481.root Elkies28.K28Z023.datum482.root Elkies28.K28Z023.datum483.root
    70898 70899 70900
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum481 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum481 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum481 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum481 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum481 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70898, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum482 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum482 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum482 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum482 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum482 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70899, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum483 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum483 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum483 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum483 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum483 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70900, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145472) =
      [(70898, 2), (70899, 2), (70900, 2)])

/-- Fully split scalar CSR row 145473, above 896537. -/
theorem row_145473 : ordinaryPi (FullData.A.row (145473 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 896537) := ⟨Elkies28.K28Z023.datum486.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145473 : Fin 149155) 896537
    Elkies28.K28Z023.datum486.translatedRoot Elkies28.K28Z023.datum487.translatedRoot Elkies28.K28Z023.datum488.translatedRoot
    Elkies28.K28Z023.datum486.exponent Elkies28.K28Z023.datum487.exponent Elkies28.K28Z023.datum488.exponent
    Elkies28.K28Z023.datum486.root Elkies28.K28Z023.datum487.root Elkies28.K28Z023.datum488.root
    70903 70904 70905
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum486 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum486 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum486 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum486 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum486 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70903, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum487 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum487 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum487 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum487 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum487 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70904, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum488 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum488 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum488 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum488 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum488 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70905, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145473) =
      [(70903, 2), (70904, 2), (70905, 2)])

/-- Fully split scalar CSR row 145474, above 896549. -/
theorem row_145474 : ordinaryPi (FullData.A.row (145474 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 896549) := ⟨Elkies28.K28Z023.datum490.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145474 : Fin 149155) 896549
    Elkies28.K28Z023.datum490.translatedRoot Elkies28.K28Z023.datum491.translatedRoot Elkies28.K28Z023.datum492.translatedRoot
    Elkies28.K28Z023.datum490.exponent Elkies28.K28Z023.datum491.exponent Elkies28.K28Z023.datum492.exponent
    Elkies28.K28Z023.datum490.root Elkies28.K28Z023.datum491.root Elkies28.K28Z023.datum492.root
    70907 70908 70909
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum490 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum490 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum490 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum490 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum490 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70907, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum491 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum491 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum491 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum491 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum491 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70908, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum492 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum492 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum492 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum492 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum492 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70909, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145474) =
      [(70907, 2), (70908, 2), (70909, 2)])

/-- Fully split scalar CSR row 145475, above 896867. -/
theorem row_145475 : ordinaryPi (FullData.A.row (145475 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 896867) := ⟨Elkies28.K28Z023.datum503.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145475 : Fin 149155) 896867
    Elkies28.K28Z023.datum503.translatedRoot Elkies28.K28Z023.datum504.translatedRoot Elkies28.K28Z023.datum505.translatedRoot
    Elkies28.K28Z023.datum503.exponent Elkies28.K28Z023.datum504.exponent Elkies28.K28Z023.datum505.exponent
    Elkies28.K28Z023.datum503.root Elkies28.K28Z023.datum504.root Elkies28.K28Z023.datum505.root
    70920 70921 70922
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum503 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum503 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum503 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum503 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum503 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70920, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum504 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum504 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum504 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum504 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum504 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70921, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum505 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum505 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum505 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum505 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum505 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70922, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145475) =
      [(70920, 2), (70921, 2), (70922, 2)])

/-- Fully split scalar CSR row 145476, above 896897. -/
theorem row_145476 : ordinaryPi (FullData.A.row (145476 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 896897) := ⟨Elkies28.K28Z023.datum507.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145476 : Fin 149155) 896897
    Elkies28.K28Z023.datum507.translatedRoot Elkies28.K28Z023.datum508.translatedRoot Elkies28.K28Z023.datum509.translatedRoot
    Elkies28.K28Z023.datum507.exponent Elkies28.K28Z023.datum508.exponent Elkies28.K28Z023.datum509.exponent
    Elkies28.K28Z023.datum507.root Elkies28.K28Z023.datum508.root Elkies28.K28Z023.datum509.root
    70924 70925 70926
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum507 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum507 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum507 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum507 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum507 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70924, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum508 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum508 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum508 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum508 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum508 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70925, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum509 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum509 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum509 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum509 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum509 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70926, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145476) =
      [(70924, 2), (70925, 2), (70926, 2)])

/-- Fully split scalar CSR row 145477, above 896927. -/
theorem row_145477 : ordinaryPi (FullData.A.row (145477 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 896927) := ⟨Elkies28.K28Z023.datum510.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145477 : Fin 149155) 896927
    Elkies28.K28Z023.datum510.translatedRoot Elkies28.K28Z023.datum511.translatedRoot Elkies28.K28Z023.datum512.translatedRoot
    Elkies28.K28Z023.datum510.exponent Elkies28.K28Z023.datum511.exponent Elkies28.K28Z023.datum512.exponent
    Elkies28.K28Z023.datum510.root Elkies28.K28Z023.datum511.root Elkies28.K28Z023.datum512.root
    70927 70928 70929
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum510 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum510 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum510 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum510 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum510 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70927, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum511 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum511 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum511 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum511 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum511 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70928, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum512 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum512 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum512 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum512 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum512 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70929, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145477) =
      [(70927, 2), (70928, 2), (70929, 2)])

/-- Fully split scalar CSR row 145478, above 896947. -/
theorem row_145478 : ordinaryPi (FullData.A.row (145478 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 896947) := ⟨Elkies28.K28Z023.datum513.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145478 : Fin 149155) 896947
    Elkies28.K28Z023.datum513.translatedRoot Elkies28.K28Z023.datum514.translatedRoot Elkies28.K28Z023.datum515.translatedRoot
    Elkies28.K28Z023.datum513.exponent Elkies28.K28Z023.datum514.exponent Elkies28.K28Z023.datum515.exponent
    Elkies28.K28Z023.datum513.root Elkies28.K28Z023.datum514.root Elkies28.K28Z023.datum515.root
    70930 70931 70932
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum513 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum513 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum513 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum513 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum513 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70930, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum514 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum514 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum514 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum514 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum514 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70931, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum515 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum515 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum515 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum515 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum515 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70932, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145478) =
      [(70930, 2), (70931, 2), (70932, 2)])

/-- Fully split scalar CSR row 145479, above 896963. -/
theorem row_145479 : ordinaryPi (FullData.A.row (145479 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 896963) := ⟨Elkies28.K28Z023.datum516.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145479 : Fin 149155) 896963
    Elkies28.K28Z023.datum516.translatedRoot Elkies28.K28Z023.datum517.translatedRoot Elkies28.K28Z023.datum518.translatedRoot
    Elkies28.K28Z023.datum516.exponent Elkies28.K28Z023.datum517.exponent Elkies28.K28Z023.datum518.exponent
    Elkies28.K28Z023.datum516.root Elkies28.K28Z023.datum517.root Elkies28.K28Z023.datum518.root
    70933 70934 70935
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum516 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum516 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum516 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum516 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum516 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70933, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum517 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum517 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum517 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum517 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum517 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum518 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum518 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum518 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum518 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum518 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70935, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145479) =
      [(70933, 2), (70934, 2), (70935, 2)])

/-- Fully split scalar CSR row 145480, above 897077. -/
theorem row_145480 : ordinaryPi (FullData.A.row (145480 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 897077) := ⟨Elkies28.K28Z023.datum523.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145480 : Fin 149155) 897077
    Elkies28.K28Z023.datum523.translatedRoot Elkies28.K28Z023.datum524.translatedRoot Elkies28.K28Z023.datum525.translatedRoot
    Elkies28.K28Z023.datum523.exponent Elkies28.K28Z023.datum524.exponent Elkies28.K28Z023.datum525.exponent
    Elkies28.K28Z023.datum523.root Elkies28.K28Z023.datum524.root Elkies28.K28Z023.datum525.root
    70940 70941 70942
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum523 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum523 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum523 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum523 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum523 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70940, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum524 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum524 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum524 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum524 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum524 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70941, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum525 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum525 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum525 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum525 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum525 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70942, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145480) =
      [(70940, 2), (70941, 2), (70942, 2)])

/-- Fully split scalar CSR row 145481, above 897137. -/
theorem row_145481 : ordinaryPi (FullData.A.row (145481 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 897137) := ⟨Elkies28.K28Z023.datum527.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145481 : Fin 149155) 897137
    Elkies28.K28Z023.datum527.translatedRoot Elkies28.K28Z023.datum528.translatedRoot Elkies28.K28Z023.datum529.translatedRoot
    Elkies28.K28Z023.datum527.exponent Elkies28.K28Z023.datum528.exponent Elkies28.K28Z023.datum529.exponent
    Elkies28.K28Z023.datum527.root Elkies28.K28Z023.datum528.root Elkies28.K28Z023.datum529.root
    70944 70945 70946
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum527 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum527 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum527 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum527 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum527 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70944, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum528 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum528 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum528 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum528 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum528 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70945, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum529 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum529 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum529 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum529 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum529 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70946, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145481) =
      [(70944, 2), (70945, 2), (70946, 2)])

/-- Fully split scalar CSR row 145482, above 897229. -/
theorem row_145482 : ordinaryPi (FullData.A.row (145482 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 897229) := ⟨Elkies28.K28Z023.datum531.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145482 : Fin 149155) 897229
    Elkies28.K28Z023.datum531.translatedRoot Elkies28.K28Z023.datum532.translatedRoot Elkies28.K28Z023.datum533.translatedRoot
    Elkies28.K28Z023.datum531.exponent Elkies28.K28Z023.datum532.exponent Elkies28.K28Z023.datum533.exponent
    Elkies28.K28Z023.datum531.root Elkies28.K28Z023.datum532.root Elkies28.K28Z023.datum533.root
    70948 70949 70950
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum531 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum531 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum531 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum531 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum531 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70948, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum532 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum532 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum532 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum532 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum532 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70949, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum533 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum533 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum533 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum533 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum533 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70950, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145482) =
      [(70948, 2), (70949, 2), (70950, 2)])

/-- Fully split scalar CSR row 145483, above 897241. -/
theorem row_145483 : ordinaryPi (FullData.A.row (145483 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 897241) := ⟨Elkies28.K28Z023.datum534.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145483 : Fin 149155) 897241
    Elkies28.K28Z023.datum534.translatedRoot Elkies28.K28Z023.datum535.translatedRoot Elkies28.K28Z023.datum536.translatedRoot
    Elkies28.K28Z023.datum534.exponent Elkies28.K28Z023.datum535.exponent Elkies28.K28Z023.datum536.exponent
    Elkies28.K28Z023.datum534.root Elkies28.K28Z023.datum535.root Elkies28.K28Z023.datum536.root
    70951 70952 70953
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum534 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum534 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum534 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum534 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum534 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70951, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum535 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum535 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum535 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum535 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum535 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70952, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum536 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum536 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum536 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum536 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum536 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70953, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145483) =
      [(70951, 2), (70952, 2), (70953, 2)])

/-- Fully split scalar CSR row 145484, above 897469. -/
theorem row_145484 : ordinaryPi (FullData.A.row (145484 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 897469) := ⟨Elkies28.K28Z023.datum545.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145484 : Fin 149155) 897469
    Elkies28.K28Z023.datum545.translatedRoot Elkies28.K28Z023.datum546.translatedRoot Elkies28.K28Z023.datum547.translatedRoot
    Elkies28.K28Z023.datum545.exponent Elkies28.K28Z023.datum546.exponent Elkies28.K28Z023.datum547.exponent
    Elkies28.K28Z023.datum545.root Elkies28.K28Z023.datum546.root Elkies28.K28Z023.datum547.root
    70962 70963 70964
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum545 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum545 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum545 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum545 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum545 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70962, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum546 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum546 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum546 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum546 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum546 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70963, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum547 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum547 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum547 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum547 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum547 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70964, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145484) =
      [(70962, 2), (70963, 2), (70964, 2)])

/-- Fully split scalar CSR row 145485, above 897527. -/
theorem row_145485 : ordinaryPi (FullData.A.row (145485 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 897527) := ⟨Elkies28.K28Z023.datum549.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145485 : Fin 149155) 897527
    Elkies28.K28Z023.datum549.translatedRoot Elkies28.K28Z023.datum550.translatedRoot Elkies28.K28Z023.datum551.translatedRoot
    Elkies28.K28Z023.datum549.exponent Elkies28.K28Z023.datum550.exponent Elkies28.K28Z023.datum551.exponent
    Elkies28.K28Z023.datum549.root Elkies28.K28Z023.datum550.root Elkies28.K28Z023.datum551.root
    70966 70967 70968
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum549 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum549 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum549 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum549 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum549 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70966, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum550 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum550 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum550 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum550 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum550 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70967, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum551 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum551 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum551 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum551 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum551 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70968, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145485) =
      [(70966, 2), (70967, 2), (70968, 2)])

/-- Fully split scalar CSR row 145486, above 897607. -/
theorem row_145486 : ordinaryPi (FullData.A.row (145486 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 897607) := ⟨Elkies28.K28Z023.datum553.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145486 : Fin 149155) 897607
    Elkies28.K28Z023.datum553.translatedRoot Elkies28.K28Z023.datum554.translatedRoot Elkies28.K28Z023.datum555.translatedRoot
    Elkies28.K28Z023.datum553.exponent Elkies28.K28Z023.datum554.exponent Elkies28.K28Z023.datum555.exponent
    Elkies28.K28Z023.datum553.root Elkies28.K28Z023.datum554.root Elkies28.K28Z023.datum555.root
    70970 70971 70972
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum553 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum553 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum553 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum553 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum553 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70970, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum554 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum554 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum554 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum554 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum554 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70971, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum555 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum555 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum555 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum555 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum555 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70972, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145486) =
      [(70970, 2), (70971, 2), (70972, 2)])

/-- Fully split scalar CSR row 145487, above 897647. -/
theorem row_145487 : ordinaryPi (FullData.A.row (145487 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 897647) := ⟨Elkies28.K28Z023.datum557.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145487 : Fin 149155) 897647
    Elkies28.K28Z023.datum557.translatedRoot Elkies28.K28Z023.datum558.translatedRoot Elkies28.K28Z023.datum559.translatedRoot
    Elkies28.K28Z023.datum557.exponent Elkies28.K28Z023.datum558.exponent Elkies28.K28Z023.datum559.exponent
    Elkies28.K28Z023.datum557.root Elkies28.K28Z023.datum558.root Elkies28.K28Z023.datum559.root
    70974 70975 70976
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum557 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum557 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum557 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum557 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum557 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70974, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum558 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum558 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum558 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum558 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum558 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70975, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum559 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum559 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum559 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum559 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum559 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70976, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145487) =
      [(70974, 2), (70975, 2), (70976, 2)])

/-- Fully split scalar CSR row 145488, above 897703. -/
theorem row_145488 : ordinaryPi (FullData.A.row (145488 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 897703) := ⟨Elkies28.K28Z023.datum562.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145488 : Fin 149155) 897703
    Elkies28.K28Z023.datum562.translatedRoot Elkies28.K28Z023.datum563.translatedRoot Elkies28.K28Z023.datum564.translatedRoot
    Elkies28.K28Z023.datum562.exponent Elkies28.K28Z023.datum563.exponent Elkies28.K28Z023.datum564.exponent
    Elkies28.K28Z023.datum562.root Elkies28.K28Z023.datum563.root Elkies28.K28Z023.datum564.root
    70979 70980 70981
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum562 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum562 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum562 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum562 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum562 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70979, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum563 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum563 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum563 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum563 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum563 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70980, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum564 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum564 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum564 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum564 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum564 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70981, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145488) =
      [(70979, 2), (70980, 2), (70981, 2)])

/-- Fully split scalar CSR row 145489, above 897781. -/
theorem row_145489 : ordinaryPi (FullData.A.row (145489 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 897781) := ⟨Elkies28.K28Z023.datum568.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145489 : Fin 149155) 897781
    Elkies28.K28Z023.datum568.translatedRoot Elkies28.K28Z023.datum569.translatedRoot Elkies28.K28Z023.datum570.translatedRoot
    Elkies28.K28Z023.datum568.exponent Elkies28.K28Z023.datum569.exponent Elkies28.K28Z023.datum570.exponent
    Elkies28.K28Z023.datum568.root Elkies28.K28Z023.datum569.root Elkies28.K28Z023.datum570.root
    70985 70986 70987
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum568 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum568 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum568 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum568 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum568 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70985, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum569 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum569 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum569 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum569 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum569 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70986, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum570 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum570 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum570 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum570 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum570 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70987, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145489) =
      [(70985, 2), (70986, 2), (70987, 2)])

/-- Fully split scalar CSR row 145490, above 897887. -/
theorem row_145490 : ordinaryPi (FullData.A.row (145490 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 897887) := ⟨Elkies28.K28Z023.datum575.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145490 : Fin 149155) 897887
    Elkies28.K28Z023.datum575.translatedRoot Elkies28.K28Z023.datum576.translatedRoot Elkies28.K28Z023.datum577.translatedRoot
    Elkies28.K28Z023.datum575.exponent Elkies28.K28Z023.datum576.exponent Elkies28.K28Z023.datum577.exponent
    Elkies28.K28Z023.datum575.root Elkies28.K28Z023.datum576.root Elkies28.K28Z023.datum577.root
    70992 70993 70994
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum575 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum575 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum575 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum575 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum575 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70992, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum576 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum576 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum576 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum576 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum576 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70993, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum577 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum577 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum577 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum577 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum577 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70994, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145490) =
      [(70992, 2), (70993, 2), (70994, 2)])

/-- Fully split scalar CSR row 145491, above 897947. -/
theorem row_145491 : ordinaryPi (FullData.A.row (145491 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 897947) := ⟨Elkies28.K28Z023.datum578.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145491 : Fin 149155) 897947
    Elkies28.K28Z023.datum578.translatedRoot Elkies28.K28Z023.datum579.translatedRoot Elkies28.K28Z023.datum580.translatedRoot
    Elkies28.K28Z023.datum578.exponent Elkies28.K28Z023.datum579.exponent Elkies28.K28Z023.datum580.exponent
    Elkies28.K28Z023.datum578.root Elkies28.K28Z023.datum579.root Elkies28.K28Z023.datum580.root
    70995 70996 70997
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum578 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum578 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum578 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum578 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum578 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70995, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum579 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum579 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum579 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum579 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum579 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70996, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum580 ∈ Elkies28.K28C354.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum580 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum580 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum580 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum580 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70997, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145491) =
      [(70995, 2), (70996, 2), (70997, 2)])

/-- Fully split scalar CSR row 145492, above 898013. -/
theorem row_145492 : ordinaryPi (FullData.A.row (145492 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 898013) := ⟨Elkies28.K28Z023.datum583.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145492 : Fin 149155) 898013
    Elkies28.K28Z023.datum583.translatedRoot Elkies28.K28Z023.datum584.translatedRoot Elkies28.K28Z023.datum585.translatedRoot
    Elkies28.K28Z023.datum583.exponent Elkies28.K28Z023.datum584.exponent Elkies28.K28Z023.datum585.exponent
    Elkies28.K28Z023.datum583.root Elkies28.K28Z023.datum584.root Elkies28.K28Z023.datum585.root
    71000 71001 71002
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum583 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum583 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum583 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum583 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum583 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71000, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum584 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum584 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum584 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum584 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum584 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71001, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum585 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum585 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum585 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum585 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum585 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71002, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145492) =
      [(71000, 2), (71001, 2), (71002, 2)])

/-- Fully split scalar CSR row 145493, above 898063. -/
theorem row_145493 : ordinaryPi (FullData.A.row (145493 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 898063) := ⟨Elkies28.K28Z023.datum588.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145493 : Fin 149155) 898063
    Elkies28.K28Z023.datum588.translatedRoot Elkies28.K28Z023.datum589.translatedRoot Elkies28.K28Z023.datum590.translatedRoot
    Elkies28.K28Z023.datum588.exponent Elkies28.K28Z023.datum589.exponent Elkies28.K28Z023.datum590.exponent
    Elkies28.K28Z023.datum588.root Elkies28.K28Z023.datum589.root Elkies28.K28Z023.datum590.root
    71005 71006 71007
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum588 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum588 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum588 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum588 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum588 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71005, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum589 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum589 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum589 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum589 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum589 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71006, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum590 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum590 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum590 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum590 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum590 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71007, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145493) =
      [(71005, 2), (71006, 2), (71007, 2)])

/-- Fully split scalar CSR row 145494, above 898091. -/
theorem row_145494 : ordinaryPi (FullData.A.row (145494 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 898091) := ⟨Elkies28.K28Z023.datum593.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145494 : Fin 149155) 898091
    Elkies28.K28Z023.datum593.translatedRoot Elkies28.K28Z023.datum594.translatedRoot Elkies28.K28Z023.datum595.translatedRoot
    Elkies28.K28Z023.datum593.exponent Elkies28.K28Z023.datum594.exponent Elkies28.K28Z023.datum595.exponent
    Elkies28.K28Z023.datum593.root Elkies28.K28Z023.datum594.root Elkies28.K28Z023.datum595.root
    71010 71011 71012
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum593 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum593 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum593 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum593 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum593 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71010, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum594 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum594 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum594 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum594 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum594 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71011, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum595 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum595 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum595 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum595 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum595 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71012, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145494) =
      [(71010, 2), (71011, 2), (71012, 2)])

/-- Fully split scalar CSR row 145495, above 898097. -/
theorem row_145495 : ordinaryPi (FullData.A.row (145495 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 898097) := ⟨Elkies28.K28Z023.datum596.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145495 : Fin 149155) 898097
    Elkies28.K28Z023.datum596.translatedRoot Elkies28.K28Z023.datum597.translatedRoot Elkies28.K28Z023.datum598.translatedRoot
    Elkies28.K28Z023.datum596.exponent Elkies28.K28Z023.datum597.exponent Elkies28.K28Z023.datum598.exponent
    Elkies28.K28Z023.datum596.root Elkies28.K28Z023.datum597.root Elkies28.K28Z023.datum598.root
    71013 71014 71015
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum596 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum596 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum596 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum596 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum596 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71013, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum597 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum597 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum597 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum597 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum597 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71014, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum598 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum598 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum598 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum598 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum598 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71015, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145495) =
      [(71013, 2), (71014, 2), (71015, 2)])

/-- Fully split scalar CSR row 145496, above 898133. -/
theorem row_145496 : ordinaryPi (FullData.A.row (145496 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 898133) := ⟨Elkies28.K28Z023.datum599.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145496 : Fin 149155) 898133
    Elkies28.K28Z023.datum599.translatedRoot Elkies28.K28Z023.datum600.translatedRoot Elkies28.K28Z023.datum601.translatedRoot
    Elkies28.K28Z023.datum599.exponent Elkies28.K28Z023.datum600.exponent Elkies28.K28Z023.datum601.exponent
    Elkies28.K28Z023.datum599.root Elkies28.K28Z023.datum600.root Elkies28.K28Z023.datum601.root
    71016 71017 71018
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum599 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum599 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum599 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum599 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum599 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71016, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum600 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum600 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum600 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum600 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum600 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71017, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum601 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum601 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum601 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum601 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum601 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71018, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145496) =
      [(71016, 2), (71017, 2), (71018, 2)])

/-- Fully split scalar CSR row 145497, above 898199. -/
theorem row_145497 : ordinaryPi (FullData.A.row (145497 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 898199) := ⟨Elkies28.K28Z023.datum605.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145497 : Fin 149155) 898199
    Elkies28.K28Z023.datum605.translatedRoot Elkies28.K28Z023.datum606.translatedRoot Elkies28.K28Z023.datum607.translatedRoot
    Elkies28.K28Z023.datum605.exponent Elkies28.K28Z023.datum606.exponent Elkies28.K28Z023.datum607.exponent
    Elkies28.K28Z023.datum605.root Elkies28.K28Z023.datum606.root Elkies28.K28Z023.datum607.root
    71022 71023 71024
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum605 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum605 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum605 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum605 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum605 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71022, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum606 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum606 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum606 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum606 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum606 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71023, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum607 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum607 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum607 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum607 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum607 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71024, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145497) =
      [(71022, 2), (71023, 2), (71024, 2)])

/-- Fully split scalar CSR row 145498, above 898427. -/
theorem row_145498 : ordinaryPi (FullData.A.row (145498 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 898427) := ⟨Elkies28.K28Z023.datum620.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145498 : Fin 149155) 898427
    Elkies28.K28Z023.datum620.translatedRoot Elkies28.K28Z023.datum621.translatedRoot Elkies28.K28Z023.datum622.translatedRoot
    Elkies28.K28Z023.datum620.exponent Elkies28.K28Z023.datum621.exponent Elkies28.K28Z023.datum622.exponent
    Elkies28.K28Z023.datum620.root Elkies28.K28Z023.datum621.root Elkies28.K28Z023.datum622.root
    71037 71038 71039
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum620 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum620 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum620 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum620 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum620 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71037, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum621 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum621 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum621 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum621 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum621 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71038, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum622 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum622 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum622 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum622 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum622 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71039, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145498) =
      [(71037, 2), (71038, 2), (71039, 2)])

/-- Fully split scalar CSR row 145499, above 898459. -/
theorem row_145499 : ordinaryPi (FullData.A.row (145499 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 898459) := ⟨Elkies28.K28Z023.datum624.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145499 : Fin 149155) 898459
    Elkies28.K28Z023.datum624.translatedRoot Elkies28.K28Z023.datum625.translatedRoot Elkies28.K28Z023.datum626.translatedRoot
    Elkies28.K28Z023.datum624.exponent Elkies28.K28Z023.datum625.exponent Elkies28.K28Z023.datum626.exponent
    Elkies28.K28Z023.datum624.root Elkies28.K28Z023.datum625.root Elkies28.K28Z023.datum626.root
    71041 71042 71043
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum624 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum624 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum624 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum624 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum624 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71041, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum625 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum625 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum625 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum625 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum625 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71042, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum626 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum626 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum626 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum626 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum626 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71043, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145499) =
      [(71041, 2), (71042, 2), (71043, 2)])

/-- Fully split scalar CSR row 145500, above 898543. -/
theorem row_145500 : ordinaryPi (FullData.A.row (145500 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 898543) := ⟨Elkies28.K28Z023.datum630.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145500 : Fin 149155) 898543
    Elkies28.K28Z023.datum630.translatedRoot Elkies28.K28Z023.datum631.translatedRoot Elkies28.K28Z023.datum632.translatedRoot
    Elkies28.K28Z023.datum630.exponent Elkies28.K28Z023.datum631.exponent Elkies28.K28Z023.datum632.exponent
    Elkies28.K28Z023.datum630.root Elkies28.K28Z023.datum631.root Elkies28.K28Z023.datum632.root
    71047 71048 71049
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum630 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum630 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum630 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum630 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum630 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71047, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum631 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum631 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum631 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum631 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum631 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71048, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum632 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum632 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum632 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum632 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum632 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71049, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145500) =
      [(71047, 2), (71048, 2), (71049, 2)])

/-- Fully split scalar CSR row 145501, above 898553. -/
theorem row_145501 : ordinaryPi (FullData.A.row (145501 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 898553) := ⟨Elkies28.K28Z023.datum633.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145501 : Fin 149155) 898553
    Elkies28.K28Z023.datum633.translatedRoot Elkies28.K28Z023.datum634.translatedRoot Elkies28.K28Z023.datum635.translatedRoot
    Elkies28.K28Z023.datum633.exponent Elkies28.K28Z023.datum634.exponent Elkies28.K28Z023.datum635.exponent
    Elkies28.K28Z023.datum633.root Elkies28.K28Z023.datum634.root Elkies28.K28Z023.datum635.root
    71050 71051 71052
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum633 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum633 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum633 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum633 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum633 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71050, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum634 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum634 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum634 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum634 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum634 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71051, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum635 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum635 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum635 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum635 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum635 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71052, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145501) =
      [(71050, 2), (71051, 2), (71052, 2)])

/-- Fully split scalar CSR row 145502, above 898717. -/
theorem row_145502 : ordinaryPi (FullData.A.row (145502 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 898717) := ⟨Elkies28.K28Z023.datum643.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145502 : Fin 149155) 898717
    Elkies28.K28Z023.datum643.translatedRoot Elkies28.K28Z023.datum644.translatedRoot Elkies28.K28Z023.datum645.translatedRoot
    Elkies28.K28Z023.datum643.exponent Elkies28.K28Z023.datum644.exponent Elkies28.K28Z023.datum645.exponent
    Elkies28.K28Z023.datum643.root Elkies28.K28Z023.datum644.root Elkies28.K28Z023.datum645.root
    71060 71061 71062
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum643 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum643 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum643 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum643 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum643 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71060, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum644 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum644 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum644 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum644 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum644 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71061, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum645 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum645 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum645 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum645 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum645 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71062, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145502) =
      [(71060, 2), (71061, 2), (71062, 2)])

/-- Fully split scalar CSR row 145503, above 898769. -/
theorem row_145503 : ordinaryPi (FullData.A.row (145503 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 898769) := ⟨Elkies28.K28Z023.datum647.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145503 : Fin 149155) 898769
    Elkies28.K28Z023.datum647.translatedRoot Elkies28.K28Z023.datum648.translatedRoot Elkies28.K28Z023.datum649.translatedRoot
    Elkies28.K28Z023.datum647.exponent Elkies28.K28Z023.datum648.exponent Elkies28.K28Z023.datum649.exponent
    Elkies28.K28Z023.datum647.root Elkies28.K28Z023.datum648.root Elkies28.K28Z023.datum649.root
    71064 71065 71066
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum647 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum647 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum647 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum647 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum647 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71064, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum648 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum648 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum648 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum648 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum648 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71065, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum649 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum649 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum649 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum649 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum649 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71066, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145503) =
      [(71064, 2), (71065, 2), (71066, 2)])

/-- Fully split scalar CSR row 145504, above 898787. -/
theorem row_145504 : ordinaryPi (FullData.A.row (145504 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 898787) := ⟨Elkies28.K28Z023.datum650.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145504 : Fin 149155) 898787
    Elkies28.K28Z023.datum650.translatedRoot Elkies28.K28Z023.datum651.translatedRoot Elkies28.K28Z023.datum652.translatedRoot
    Elkies28.K28Z023.datum650.exponent Elkies28.K28Z023.datum651.exponent Elkies28.K28Z023.datum652.exponent
    Elkies28.K28Z023.datum650.root Elkies28.K28Z023.datum651.root Elkies28.K28Z023.datum652.root
    71067 71068 71069
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum650 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum650 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum650 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum650 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum650 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71067, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum651 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum651 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum651 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum651 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum651 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71068, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum652 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum652 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum652 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum652 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum652 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71069, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145504) =
      [(71067, 2), (71068, 2), (71069, 2)])

/-- Fully split scalar CSR row 145505, above 898867. -/
theorem row_145505 : ordinaryPi (FullData.A.row (145505 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 898867) := ⟨Elkies28.K28Z023.datum655.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145505 : Fin 149155) 898867
    Elkies28.K28Z023.datum655.translatedRoot Elkies28.K28Z023.datum656.translatedRoot Elkies28.K28Z023.datum657.translatedRoot
    Elkies28.K28Z023.datum655.exponent Elkies28.K28Z023.datum656.exponent Elkies28.K28Z023.datum657.exponent
    Elkies28.K28Z023.datum655.root Elkies28.K28Z023.datum656.root Elkies28.K28Z023.datum657.root
    71072 71073 71074
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum655 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum655 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum655 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum655 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum655 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71072, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum656 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum656 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum656 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum656 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum656 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71073, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum657 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum657 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum657 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum657 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum657 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71074, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145505) =
      [(71072, 2), (71073, 2), (71074, 2)])

/-- Fully split scalar CSR row 145506, above 898987. -/
theorem row_145506 : ordinaryPi (FullData.A.row (145506 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 898987) := ⟨Elkies28.K28Z023.datum661.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145506 : Fin 149155) 898987
    Elkies28.K28Z023.datum661.translatedRoot Elkies28.K28Z023.datum662.translatedRoot Elkies28.K28Z023.datum663.translatedRoot
    Elkies28.K28Z023.datum661.exponent Elkies28.K28Z023.datum662.exponent Elkies28.K28Z023.datum663.exponent
    Elkies28.K28Z023.datum661.root Elkies28.K28Z023.datum662.root Elkies28.K28Z023.datum663.root
    71078 71079 71080
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum661 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum661 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum661 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum661 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum661 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71078, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum662 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum662 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum662 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum662 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum662 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71079, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum663 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum663 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum663 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum663 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum663 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71080, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145506) =
      [(71078, 2), (71079, 2), (71080, 2)])

/-- Fully split scalar CSR row 145507, above 899051. -/
theorem row_145507 : ordinaryPi (FullData.A.row (145507 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 899051) := ⟨Elkies28.K28Z023.datum665.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145507 : Fin 149155) 899051
    Elkies28.K28Z023.datum665.translatedRoot Elkies28.K28Z023.datum666.translatedRoot Elkies28.K28Z023.datum667.translatedRoot
    Elkies28.K28Z023.datum665.exponent Elkies28.K28Z023.datum666.exponent Elkies28.K28Z023.datum667.exponent
    Elkies28.K28Z023.datum665.root Elkies28.K28Z023.datum666.root Elkies28.K28Z023.datum667.root
    71082 71083 71084
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum665 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum665 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum665 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum665 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum665 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71082, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum666 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum666 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum666 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum666 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum666 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71083, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum667 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum667 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum667 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum667 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum667 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71084, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145507) =
      [(71082, 2), (71083, 2), (71084, 2)])

/-- Fully split scalar CSR row 145508, above 899179. -/
theorem row_145508 : ordinaryPi (FullData.A.row (145508 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 899179) := ⟨Elkies28.K28Z023.datum673.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145508 : Fin 149155) 899179
    Elkies28.K28Z023.datum673.translatedRoot Elkies28.K28Z023.datum674.translatedRoot Elkies28.K28Z023.datum675.translatedRoot
    Elkies28.K28Z023.datum673.exponent Elkies28.K28Z023.datum674.exponent Elkies28.K28Z023.datum675.exponent
    Elkies28.K28Z023.datum673.root Elkies28.K28Z023.datum674.root Elkies28.K28Z023.datum675.root
    71090 71091 71092
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum673 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum673 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum673 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum673 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum673 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71090, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum674 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum674 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum674 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum674 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum674 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum675 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum675 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum675 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum675 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum675 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71092, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145508) =
      [(71090, 2), (71091, 2), (71092, 2)])

/-- Fully split scalar CSR row 145509, above 899183. -/
theorem row_145509 : ordinaryPi (FullData.A.row (145509 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 899183) := ⟨Elkies28.K28Z023.datum676.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145509 : Fin 149155) 899183
    Elkies28.K28Z023.datum676.translatedRoot Elkies28.K28Z023.datum677.translatedRoot Elkies28.K28Z023.datum678.translatedRoot
    Elkies28.K28Z023.datum676.exponent Elkies28.K28Z023.datum677.exponent Elkies28.K28Z023.datum678.exponent
    Elkies28.K28Z023.datum676.root Elkies28.K28Z023.datum677.root Elkies28.K28Z023.datum678.root
    71093 71094 71095
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum676 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum676 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum676 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum676 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum676 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71093, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum677 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum677 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum677 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum677 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum677 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71094, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum678 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum678 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum678 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum678 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum678 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71095, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145509) =
      [(71093, 2), (71094, 2), (71095, 2)])

/-- Fully split scalar CSR row 145510, above 899189. -/
theorem row_145510 : ordinaryPi (FullData.A.row (145510 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 899189) := ⟨Elkies28.K28Z023.datum679.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145510 : Fin 149155) 899189
    Elkies28.K28Z023.datum679.translatedRoot Elkies28.K28Z023.datum680.translatedRoot Elkies28.K28Z023.datum681.translatedRoot
    Elkies28.K28Z023.datum679.exponent Elkies28.K28Z023.datum680.exponent Elkies28.K28Z023.datum681.exponent
    Elkies28.K28Z023.datum679.root Elkies28.K28Z023.datum680.root Elkies28.K28Z023.datum681.root
    71096 71097 71098
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum679 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum679 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum679 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum679 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum679 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71096, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum680 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum680 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum680 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum680 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum680 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71097, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum681 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum681 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum681 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum681 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum681 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71098, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145510) =
      [(71096, 2), (71097, 2), (71098, 2)])

/-- Fully split scalar CSR row 145511, above 899429. -/
theorem row_145511 : ordinaryPi (FullData.A.row (145511 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 899429) := ⟨Elkies28.K28Z023.datum688.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145511 : Fin 149155) 899429
    Elkies28.K28Z023.datum688.translatedRoot Elkies28.K28Z023.datum689.translatedRoot Elkies28.K28Z023.datum690.translatedRoot
    Elkies28.K28Z023.datum688.exponent Elkies28.K28Z023.datum689.exponent Elkies28.K28Z023.datum690.exponent
    Elkies28.K28Z023.datum688.root Elkies28.K28Z023.datum689.root Elkies28.K28Z023.datum690.root
    71105 71106 71107
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum688 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum688 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum688 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum688 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum688 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71105, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum689 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum689 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum689 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum689 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum689 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71106, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum690 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum690 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum690 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum690 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum690 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71107, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145511) =
      [(71105, 2), (71106, 2), (71107, 2)])

/-- Fully split scalar CSR row 145512, above 899447. -/
theorem row_145512 : ordinaryPi (FullData.A.row (145512 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 899447) := ⟨Elkies28.K28Z023.datum691.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145512 : Fin 149155) 899447
    Elkies28.K28Z023.datum691.translatedRoot Elkies28.K28Z023.datum692.translatedRoot Elkies28.K28Z023.datum693.translatedRoot
    Elkies28.K28Z023.datum691.exponent Elkies28.K28Z023.datum692.exponent Elkies28.K28Z023.datum693.exponent
    Elkies28.K28Z023.datum691.root Elkies28.K28Z023.datum692.root Elkies28.K28Z023.datum693.root
    71108 71109 71110
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum691 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum691 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum691 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum691 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum691 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71108, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum692 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum692 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum692 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum692 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum692 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71109, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum693 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum693 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum693 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum693 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum693 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71110, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145512) =
      [(71108, 2), (71109, 2), (71110, 2)])

/-- Fully split scalar CSR row 145513, above 899617. -/
theorem row_145513 : ordinaryPi (FullData.A.row (145513 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 899617) := ⟨Elkies28.K28Z023.datum698.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145513 : Fin 149155) 899617
    Elkies28.K28Z023.datum698.translatedRoot Elkies28.K28Z023.datum699.translatedRoot Elkies28.K28Z023.datum700.translatedRoot
    Elkies28.K28Z023.datum698.exponent Elkies28.K28Z023.datum699.exponent Elkies28.K28Z023.datum700.exponent
    Elkies28.K28Z023.datum698.root Elkies28.K28Z023.datum699.root Elkies28.K28Z023.datum700.root
    71115 71116 71117
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum698 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum698 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum698 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum698 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum698 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71115, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum699 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum699 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum699 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum699 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum699 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71116, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum700 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum700 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum700 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum700 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum700 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71117, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145513) =
      [(71115, 2), (71116, 2), (71117, 2)])

/-- Fully split scalar CSR row 145514, above 899693. -/
theorem row_145514 : ordinaryPi (FullData.A.row (145514 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 899693) := ⟨Elkies28.K28Z023.datum703.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145514 : Fin 149155) 899693
    Elkies28.K28Z023.datum703.translatedRoot Elkies28.K28Z023.datum704.translatedRoot Elkies28.K28Z023.datum705.translatedRoot
    Elkies28.K28Z023.datum703.exponent Elkies28.K28Z023.datum704.exponent Elkies28.K28Z023.datum705.exponent
    Elkies28.K28Z023.datum703.root Elkies28.K28Z023.datum704.root Elkies28.K28Z023.datum705.root
    71120 71121 71122
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum703 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum703 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum703 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum703 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum703 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71120, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum704 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum704 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum704 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum704 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum704 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71121, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum705 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum705 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum705 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum705 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum705 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71122, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145514) =
      [(71120, 2), (71121, 2), (71122, 2)])

/-- Fully split scalar CSR row 145515, above 899753. -/
theorem row_145515 : ordinaryPi (FullData.A.row (145515 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 899753) := ⟨Elkies28.K28Z023.datum708.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145515 : Fin 149155) 899753
    Elkies28.K28Z023.datum708.translatedRoot Elkies28.K28Z023.datum709.translatedRoot Elkies28.K28Z023.datum710.translatedRoot
    Elkies28.K28Z023.datum708.exponent Elkies28.K28Z023.datum709.exponent Elkies28.K28Z023.datum710.exponent
    Elkies28.K28Z023.datum708.root Elkies28.K28Z023.datum709.root Elkies28.K28Z023.datum710.root
    71125 71126 71127
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum708 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum708 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum708 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum708 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum708 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71125, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum709 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum709 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum709 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum709 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum709 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71126, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum710 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum710 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum710 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum710 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum710 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71127, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145515) =
      [(71125, 2), (71126, 2), (71127, 2)])

/-- Fully split scalar CSR row 145516, above 899761. -/
theorem row_145516 : ordinaryPi (FullData.A.row (145516 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 899761) := ⟨Elkies28.K28Z023.datum711.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145516 : Fin 149155) 899761
    Elkies28.K28Z023.datum711.translatedRoot Elkies28.K28Z023.datum712.translatedRoot Elkies28.K28Z023.datum713.translatedRoot
    Elkies28.K28Z023.datum711.exponent Elkies28.K28Z023.datum712.exponent Elkies28.K28Z023.datum713.exponent
    Elkies28.K28Z023.datum711.root Elkies28.K28Z023.datum712.root Elkies28.K28Z023.datum713.root
    71128 71129 71130
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum711 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum711 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum711 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum711 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum711 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71128, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum712 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum712 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum712 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum712 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum712 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71129, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum713 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum713 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum713 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum713 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum713 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71130, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145516) =
      [(71128, 2), (71129, 2), (71130, 2)])

/-- Fully split scalar CSR row 145517, above 899881. -/
theorem row_145517 : ordinaryPi (FullData.A.row (145517 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 899881) := ⟨Elkies28.K28Z023.datum719.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145517 : Fin 149155) 899881
    Elkies28.K28Z023.datum719.translatedRoot Elkies28.K28Z023.datum720.translatedRoot Elkies28.K28Z023.datum721.translatedRoot
    Elkies28.K28Z023.datum719.exponent Elkies28.K28Z023.datum720.exponent Elkies28.K28Z023.datum721.exponent
    Elkies28.K28Z023.datum719.root Elkies28.K28Z023.datum720.root Elkies28.K28Z023.datum721.root
    71136 71137 71138
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum719 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum719 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum719 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum719 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum719 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71136, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum720 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum720 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum720 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum720 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum720 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71137, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum721 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum721 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum721 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum721 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum721 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71138, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145517) =
      [(71136, 2), (71137, 2), (71138, 2)])

/-- Fully split scalar CSR row 145518, above 900103. -/
theorem row_145518 : ordinaryPi (FullData.A.row (145518 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 900103) := ⟨Elkies28.K28Z023.datum729.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145518 : Fin 149155) 900103
    Elkies28.K28Z023.datum729.translatedRoot Elkies28.K28Z023.datum730.translatedRoot Elkies28.K28Z023.datum731.translatedRoot
    Elkies28.K28Z023.datum729.exponent Elkies28.K28Z023.datum730.exponent Elkies28.K28Z023.datum731.exponent
    Elkies28.K28Z023.datum729.root Elkies28.K28Z023.datum730.root Elkies28.K28Z023.datum731.root
    71146 71147 71148
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum729 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum729 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum729 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum729 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum729 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71146, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum730 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum730 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum730 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum730 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum730 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71147, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum731 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum731 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum731 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum731 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum731 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71148, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145518) =
      [(71146, 2), (71147, 2), (71148, 2)])

/-- Fully split scalar CSR row 145519, above 900143. -/
theorem row_145519 : ordinaryPi (FullData.A.row (145519 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 900143) := ⟨Elkies28.K28Z023.datum734.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145519 : Fin 149155) 900143
    Elkies28.K28Z023.datum734.translatedRoot Elkies28.K28Z023.datum735.translatedRoot Elkies28.K28Z023.datum736.translatedRoot
    Elkies28.K28Z023.datum734.exponent Elkies28.K28Z023.datum735.exponent Elkies28.K28Z023.datum736.exponent
    Elkies28.K28Z023.datum734.root Elkies28.K28Z023.datum735.root Elkies28.K28Z023.datum736.root
    71151 71152 71153
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum734 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum734 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum734 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum734 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum734 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71151, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum735 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum735 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum735 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum735 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum735 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71152, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum736 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum736 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum736 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum736 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum736 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71153, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145519) =
      [(71151, 2), (71152, 2), (71153, 2)])

/-- Fully split scalar CSR row 145520, above 900157. -/
theorem row_145520 : ordinaryPi (FullData.A.row (145520 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 900157) := ⟨Elkies28.K28Z023.datum737.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145520 : Fin 149155) 900157
    Elkies28.K28Z023.datum737.translatedRoot Elkies28.K28Z023.datum738.translatedRoot Elkies28.K28Z023.datum739.translatedRoot
    Elkies28.K28Z023.datum737.exponent Elkies28.K28Z023.datum738.exponent Elkies28.K28Z023.datum739.exponent
    Elkies28.K28Z023.datum737.root Elkies28.K28Z023.datum738.root Elkies28.K28Z023.datum739.root
    71154 71155 71156
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum737 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum737 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum737 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum737 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum737 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71154, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum738 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum738 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum738 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum738 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum738 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71155, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum739 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum739 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum739 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum739 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum739 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71156, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145520) =
      [(71154, 2), (71155, 2), (71156, 2)])

/-- Fully split scalar CSR row 145521, above 900253. -/
theorem row_145521 : ordinaryPi (FullData.A.row (145521 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 900253) := ⟨Elkies28.K28Z023.datum745.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145521 : Fin 149155) 900253
    Elkies28.K28Z023.datum745.translatedRoot Elkies28.K28Z023.datum746.translatedRoot Elkies28.K28Z023.datum747.translatedRoot
    Elkies28.K28Z023.datum745.exponent Elkies28.K28Z023.datum746.exponent Elkies28.K28Z023.datum747.exponent
    Elkies28.K28Z023.datum745.root Elkies28.K28Z023.datum746.root Elkies28.K28Z023.datum747.root
    71162 71163 71164
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum745 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum745 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum745 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum745 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum745 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71162, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum746 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum746 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum746 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum746 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum746 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71163, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum747 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum747 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum747 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum747 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum747 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71164, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145521) =
      [(71162, 2), (71163, 2), (71164, 2)])

/-- Fully split scalar CSR row 145522, above 900539. -/
theorem row_145522 : ordinaryPi (FullData.A.row (145522 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 900539) := ⟨Elkies28.K28Z023.datum759.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145522 : Fin 149155) 900539
    Elkies28.K28Z023.datum759.translatedRoot Elkies28.K28Z023.datum760.translatedRoot Elkies28.K28Z023.datum761.translatedRoot
    Elkies28.K28Z023.datum759.exponent Elkies28.K28Z023.datum760.exponent Elkies28.K28Z023.datum761.exponent
    Elkies28.K28Z023.datum759.root Elkies28.K28Z023.datum760.root Elkies28.K28Z023.datum761.root
    71176 71177 71178
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum759 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum759 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum759 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum759 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum759 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71176, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum760 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum760 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum760 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum760 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum760 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71177, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum761 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum761 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum761 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum761 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum761 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71178, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145522) =
      [(71176, 2), (71177, 2), (71178, 2)])

/-- Fully split scalar CSR row 145523, above 900587. -/
theorem row_145523 : ordinaryPi (FullData.A.row (145523 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 900587) := ⟨Elkies28.K28Z023.datum766.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145523 : Fin 149155) 900587
    Elkies28.K28Z023.datum766.translatedRoot Elkies28.K28Z023.datum767.translatedRoot Elkies28.K28Z023.datum768.translatedRoot
    Elkies28.K28Z023.datum766.exponent Elkies28.K28Z023.datum767.exponent Elkies28.K28Z023.datum768.exponent
    Elkies28.K28Z023.datum766.root Elkies28.K28Z023.datum767.root Elkies28.K28Z023.datum768.root
    71183 71184 71185
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum766 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum766 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum766 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum766 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum766 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71183, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum767 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum767 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum767 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum767 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum767 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71184, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum768 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum768 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum768 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum768 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum768 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71185, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145523) =
      [(71183, 2), (71184, 2), (71185, 2)])

/-- Fully split scalar CSR row 145524, above 900589. -/
theorem row_145524 : ordinaryPi (FullData.A.row (145524 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 900589) := ⟨Elkies28.K28Z023.datum769.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145524 : Fin 149155) 900589
    Elkies28.K28Z023.datum769.translatedRoot Elkies28.K28Z023.datum770.translatedRoot Elkies28.K28Z023.datum771.translatedRoot
    Elkies28.K28Z023.datum769.exponent Elkies28.K28Z023.datum770.exponent Elkies28.K28Z023.datum771.exponent
    Elkies28.K28Z023.datum769.root Elkies28.K28Z023.datum770.root Elkies28.K28Z023.datum771.root
    71186 71187 71188
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum769 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum769 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum769 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum769 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum769 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71186, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum770 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum770 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum770 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum770 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum770 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71187, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum771 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum771 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum771 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum771 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum771 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71188, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145524) =
      [(71186, 2), (71187, 2), (71188, 2)])

/-- Fully split scalar CSR row 145525, above 900607. -/
theorem row_145525 : ordinaryPi (FullData.A.row (145525 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 900607) := ⟨Elkies28.K28Z023.datum773.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145525 : Fin 149155) 900607
    Elkies28.K28Z023.datum773.translatedRoot Elkies28.K28Z023.datum774.translatedRoot Elkies28.K28Z023.datum775.translatedRoot
    Elkies28.K28Z023.datum773.exponent Elkies28.K28Z023.datum774.exponent Elkies28.K28Z023.datum775.exponent
    Elkies28.K28Z023.datum773.root Elkies28.K28Z023.datum774.root Elkies28.K28Z023.datum775.root
    71190 71191 71192
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum773 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum773 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum773 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum773 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum773 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71190, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum774 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum774 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum774 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum774 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum774 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71191, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum775 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum775 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum775 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum775 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum775 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71192, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145525) =
      [(71190, 2), (71191, 2), (71192, 2)])

/-- Fully split scalar CSR row 145526, above 900689. -/
theorem row_145526 : ordinaryPi (FullData.A.row (145526 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 900689) := ⟨Elkies28.K28Z023.datum778.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145526 : Fin 149155) 900689
    Elkies28.K28Z023.datum778.translatedRoot Elkies28.K28Z023.datum779.translatedRoot Elkies28.K28Z023.datum780.translatedRoot
    Elkies28.K28Z023.datum778.exponent Elkies28.K28Z023.datum779.exponent Elkies28.K28Z023.datum780.exponent
    Elkies28.K28Z023.datum778.root Elkies28.K28Z023.datum779.root Elkies28.K28Z023.datum780.root
    71195 71196 71197
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum778 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum778 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum778 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum778 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum778 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71195, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum779 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum779 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum779 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum779 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum779 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum780 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum780 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum780 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum780 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum780 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71197, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145526) =
      [(71195, 2), (71196, 2), (71197, 2)])

/-- Fully split scalar CSR row 145527, above 900701. -/
theorem row_145527 : ordinaryPi (FullData.A.row (145527 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 900701) := ⟨Elkies28.K28Z023.datum781.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145527 : Fin 149155) 900701
    Elkies28.K28Z023.datum781.translatedRoot Elkies28.K28Z023.datum782.translatedRoot Elkies28.K28Z023.datum783.translatedRoot
    Elkies28.K28Z023.datum781.exponent Elkies28.K28Z023.datum782.exponent Elkies28.K28Z023.datum783.exponent
    Elkies28.K28Z023.datum781.root Elkies28.K28Z023.datum782.root Elkies28.K28Z023.datum783.root
    71198 71199 71200
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum781 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum781 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum781 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum781 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum781 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71198, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum782 ∈ Elkies28.K28C355.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum782 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum782 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum782 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum782 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71199, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum783 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum783 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum783 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum783 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum783 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71200, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145527) =
      [(71198, 2), (71199, 2), (71200, 2)])

/-- Fully split scalar CSR row 145528, above 900761. -/
theorem row_145528 : ordinaryPi (FullData.A.row (145528 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 900761) := ⟨Elkies28.K28Z023.datum787.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145528 : Fin 149155) 900761
    Elkies28.K28Z023.datum787.translatedRoot Elkies28.K28Z023.datum788.translatedRoot Elkies28.K28Z023.datum789.translatedRoot
    Elkies28.K28Z023.datum787.exponent Elkies28.K28Z023.datum788.exponent Elkies28.K28Z023.datum789.exponent
    Elkies28.K28Z023.datum787.root Elkies28.K28Z023.datum788.root Elkies28.K28Z023.datum789.root
    71204 71205 71206
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum787 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum787 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum787 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum787 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum787 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71204, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum788 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum788 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum788 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum788 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum788 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71205, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum789 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum789 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum789 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum789 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum789 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71206, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145528) =
      [(71204, 2), (71205, 2), (71206, 2)])

/-- Fully split scalar CSR row 145529, above 900803. -/
theorem row_145529 : ordinaryPi (FullData.A.row (145529 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 900803) := ⟨Elkies28.K28Z023.datum793.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145529 : Fin 149155) 900803
    Elkies28.K28Z023.datum793.translatedRoot Elkies28.K28Z023.datum794.translatedRoot Elkies28.K28Z023.datum795.translatedRoot
    Elkies28.K28Z023.datum793.exponent Elkies28.K28Z023.datum794.exponent Elkies28.K28Z023.datum795.exponent
    Elkies28.K28Z023.datum793.root Elkies28.K28Z023.datum794.root Elkies28.K28Z023.datum795.root
    71210 71211 71212
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum793 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum793 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum793 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum793 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum793 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71210, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum794 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum794 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum794 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum794 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum794 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71211, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum795 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum795 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum795 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum795 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum795 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71212, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145529) =
      [(71210, 2), (71211, 2), (71212, 2)])

/-- Fully split scalar CSR row 145530, above 900817. -/
theorem row_145530 : ordinaryPi (FullData.A.row (145530 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 900817) := ⟨Elkies28.K28Z023.datum796.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145530 : Fin 149155) 900817
    Elkies28.K28Z023.datum796.translatedRoot Elkies28.K28Z023.datum797.translatedRoot Elkies28.K28Z023.datum798.translatedRoot
    Elkies28.K28Z023.datum796.exponent Elkies28.K28Z023.datum797.exponent Elkies28.K28Z023.datum798.exponent
    Elkies28.K28Z023.datum796.root Elkies28.K28Z023.datum797.root Elkies28.K28Z023.datum798.root
    71213 71214 71215
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum796 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum796 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum796 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum796 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum796 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71213, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum797 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum797 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum797 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum797 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum797 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum798 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum798 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum798 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum798 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum798 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71215, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145530) =
      [(71213, 2), (71214, 2), (71215, 2)])

/-- Fully split scalar CSR row 145531, above 900917. -/
theorem row_145531 : ordinaryPi (FullData.A.row (145531 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 900917) := ⟨Elkies28.K28Z023.datum800.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145531 : Fin 149155) 900917
    Elkies28.K28Z023.datum800.translatedRoot Elkies28.K28Z023.datum801.translatedRoot Elkies28.K28Z023.datum802.translatedRoot
    Elkies28.K28Z023.datum800.exponent Elkies28.K28Z023.datum801.exponent Elkies28.K28Z023.datum802.exponent
    Elkies28.K28Z023.datum800.root Elkies28.K28Z023.datum801.root Elkies28.K28Z023.datum802.root
    71217 71218 71219
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum800 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum800 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum800 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum800 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum800 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum801 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum801 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum801 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum801 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum801 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71218, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum802 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum802 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum802 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum802 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum802 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71219, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145531) =
      [(71217, 2), (71218, 2), (71219, 2)])

/-- Fully split scalar CSR row 145532, above 900931. -/
theorem row_145532 : ordinaryPi (FullData.A.row (145532 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 900931) := ⟨Elkies28.K28Z023.datum803.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145532 : Fin 149155) 900931
    Elkies28.K28Z023.datum803.translatedRoot Elkies28.K28Z023.datum804.translatedRoot Elkies28.K28Z023.datum805.translatedRoot
    Elkies28.K28Z023.datum803.exponent Elkies28.K28Z023.datum804.exponent Elkies28.K28Z023.datum805.exponent
    Elkies28.K28Z023.datum803.root Elkies28.K28Z023.datum804.root Elkies28.K28Z023.datum805.root
    71220 71221 71222
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum803 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum803 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum803 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum803 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum803 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71220, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum804 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum804 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum804 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum804 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum804 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum805 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum805 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum805 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum805 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum805 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71222, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145532) =
      [(71220, 2), (71221, 2), (71222, 2)])

/-- Fully split scalar CSR row 145533, above 900937. -/
theorem row_145533 : ordinaryPi (FullData.A.row (145533 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 900937) := ⟨Elkies28.K28Z023.datum806.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145533 : Fin 149155) 900937
    Elkies28.K28Z023.datum806.translatedRoot Elkies28.K28Z023.datum807.translatedRoot Elkies28.K28Z023.datum808.translatedRoot
    Elkies28.K28Z023.datum806.exponent Elkies28.K28Z023.datum807.exponent Elkies28.K28Z023.datum808.exponent
    Elkies28.K28Z023.datum806.root Elkies28.K28Z023.datum807.root Elkies28.K28Z023.datum808.root
    71223 71224 71225
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum806 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum806 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum806 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum806 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum806 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71223, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum807 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum807 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum807 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum807 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum807 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71224, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum808 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum808 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum808 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum808 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum808 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71225, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145533) =
      [(71223, 2), (71224, 2), (71225, 2)])

/-- Fully split scalar CSR row 145534, above 900973. -/
theorem row_145534 : ordinaryPi (FullData.A.row (145534 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 900973) := ⟨Elkies28.K28Z023.datum811.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145534 : Fin 149155) 900973
    Elkies28.K28Z023.datum811.translatedRoot Elkies28.K28Z023.datum812.translatedRoot Elkies28.K28Z023.datum813.translatedRoot
    Elkies28.K28Z023.datum811.exponent Elkies28.K28Z023.datum812.exponent Elkies28.K28Z023.datum813.exponent
    Elkies28.K28Z023.datum811.root Elkies28.K28Z023.datum812.root Elkies28.K28Z023.datum813.root
    71228 71229 71230
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum811 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum811 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum811 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum811 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum811 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71228, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum812 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum812 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum812 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum812 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum812 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71229, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum813 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum813 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum813 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum813 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum813 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71230, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145534) =
      [(71228, 2), (71229, 2), (71230, 2)])

/-- Fully split scalar CSR row 145535, above 901169. -/
theorem row_145535 : ordinaryPi (FullData.A.row (145535 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 901169) := ⟨Elkies28.K28Z023.datum820.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145535 : Fin 149155) 901169
    Elkies28.K28Z023.datum820.translatedRoot Elkies28.K28Z023.datum821.translatedRoot Elkies28.K28Z023.datum822.translatedRoot
    Elkies28.K28Z023.datum820.exponent Elkies28.K28Z023.datum821.exponent Elkies28.K28Z023.datum822.exponent
    Elkies28.K28Z023.datum820.root Elkies28.K28Z023.datum821.root Elkies28.K28Z023.datum822.root
    71237 71238 71239
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum820 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum820 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum820 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum820 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum820 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71237, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum821 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum821 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum821 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum821 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum821 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71238, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum822 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum822 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum822 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum822 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum822 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71239, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145535) =
      [(71237, 2), (71238, 2), (71239, 2)])

/-- Fully split scalar CSR row 145536, above 901213. -/
theorem row_145536 : ordinaryPi (FullData.A.row (145536 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 901213) := ⟨Elkies28.K28Z023.datum827.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145536 : Fin 149155) 901213
    Elkies28.K28Z023.datum827.translatedRoot Elkies28.K28Z023.datum828.translatedRoot Elkies28.K28Z023.datum829.translatedRoot
    Elkies28.K28Z023.datum827.exponent Elkies28.K28Z023.datum828.exponent Elkies28.K28Z023.datum829.exponent
    Elkies28.K28Z023.datum827.root Elkies28.K28Z023.datum828.root Elkies28.K28Z023.datum829.root
    71244 71245 71246
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum827 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum827 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum827 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum827 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum827 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum828 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum828 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum828 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum828 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum828 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71245, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum829 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum829 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum829 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum829 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum829 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71246, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145536) =
      [(71244, 2), (71245, 2), (71246, 2)])

/-- Fully split scalar CSR row 145537, above 901273. -/
theorem row_145537 : ordinaryPi (FullData.A.row (145537 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 901273) := ⟨Elkies28.K28Z023.datum831.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145537 : Fin 149155) 901273
    Elkies28.K28Z023.datum831.translatedRoot Elkies28.K28Z023.datum832.translatedRoot Elkies28.K28Z023.datum833.translatedRoot
    Elkies28.K28Z023.datum831.exponent Elkies28.K28Z023.datum832.exponent Elkies28.K28Z023.datum833.exponent
    Elkies28.K28Z023.datum831.root Elkies28.K28Z023.datum832.root Elkies28.K28Z023.datum833.root
    71248 71249 71250
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum831 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum831 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum831 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum831 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum831 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71248, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum832 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum832 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum832 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum832 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum832 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71249, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum833 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum833 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum833 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum833 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum833 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71250, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145537) =
      [(71248, 2), (71249, 2), (71250, 2)])

/-- Fully split scalar CSR row 145538, above 901427. -/
theorem row_145538 : ordinaryPi (FullData.A.row (145538 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 901427) := ⟨Elkies28.K28Z023.datum838.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145538 : Fin 149155) 901427
    Elkies28.K28Z023.datum838.translatedRoot Elkies28.K28Z023.datum839.translatedRoot Elkies28.K28Z023.datum840.translatedRoot
    Elkies28.K28Z023.datum838.exponent Elkies28.K28Z023.datum839.exponent Elkies28.K28Z023.datum840.exponent
    Elkies28.K28Z023.datum838.root Elkies28.K28Z023.datum839.root Elkies28.K28Z023.datum840.root
    71255 71256 71257
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum838 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum838 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum838 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum838 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum838 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71255, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum839 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum839 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum839 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum839 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum839 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71256, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum840 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum840 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum840 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum840 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum840 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71257, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145538) =
      [(71255, 2), (71256, 2), (71257, 2)])

/-- Fully split scalar CSR row 145539, above 901451. -/
theorem row_145539 : ordinaryPi (FullData.A.row (145539 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 901451) := ⟨Elkies28.K28Z023.datum843.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145539 : Fin 149155) 901451
    Elkies28.K28Z023.datum843.translatedRoot Elkies28.K28Z023.datum844.translatedRoot Elkies28.K28Z023.datum845.translatedRoot
    Elkies28.K28Z023.datum843.exponent Elkies28.K28Z023.datum844.exponent Elkies28.K28Z023.datum845.exponent
    Elkies28.K28Z023.datum843.root Elkies28.K28Z023.datum844.root Elkies28.K28Z023.datum845.root
    71260 71261 71262
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum843 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum843 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum843 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum843 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum843 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71260, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum844 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum844 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum844 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum844 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum844 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71261, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum845 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum845 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum845 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum845 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum845 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71262, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145539) =
      [(71260, 2), (71261, 2), (71262, 2)])

/-- Fully split scalar CSR row 145540, above 901457. -/
theorem row_145540 : ordinaryPi (FullData.A.row (145540 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 901457) := ⟨Elkies28.K28Z023.datum846.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145540 : Fin 149155) 901457
    Elkies28.K28Z023.datum846.translatedRoot Elkies28.K28Z023.datum847.translatedRoot Elkies28.K28Z023.datum848.translatedRoot
    Elkies28.K28Z023.datum846.exponent Elkies28.K28Z023.datum847.exponent Elkies28.K28Z023.datum848.exponent
    Elkies28.K28Z023.datum846.root Elkies28.K28Z023.datum847.root Elkies28.K28Z023.datum848.root
    71263 71264 71265
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum846 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum846 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum846 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum846 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum846 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71263, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum847 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum847 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum847 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum847 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum847 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71264, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum848 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum848 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum848 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum848 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum848 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71265, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145540) =
      [(71263, 2), (71264, 2), (71265, 2)])

/-- Fully split scalar CSR row 145541, above 901489. -/
theorem row_145541 : ordinaryPi (FullData.A.row (145541 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 901489) := ⟨Elkies28.K28Z023.datum850.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145541 : Fin 149155) 901489
    Elkies28.K28Z023.datum850.translatedRoot Elkies28.K28Z023.datum851.translatedRoot Elkies28.K28Z023.datum852.translatedRoot
    Elkies28.K28Z023.datum850.exponent Elkies28.K28Z023.datum851.exponent Elkies28.K28Z023.datum852.exponent
    Elkies28.K28Z023.datum850.root Elkies28.K28Z023.datum851.root Elkies28.K28Z023.datum852.root
    71267 71268 71269
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum850 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum850 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum850 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum850 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum850 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71267, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum851 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum851 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum851 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum851 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum851 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71268, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum852 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum852 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum852 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum852 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum852 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71269, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145541) =
      [(71267, 2), (71268, 2), (71269, 2)])

/-- Fully split scalar CSR row 145542, above 901679. -/
theorem row_145542 : ordinaryPi (FullData.A.row (145542 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 901679) := ⟨Elkies28.K28Z023.datum859.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145542 : Fin 149155) 901679
    Elkies28.K28Z023.datum859.translatedRoot Elkies28.K28Z023.datum860.translatedRoot Elkies28.K28Z023.datum861.translatedRoot
    Elkies28.K28Z023.datum859.exponent Elkies28.K28Z023.datum860.exponent Elkies28.K28Z023.datum861.exponent
    Elkies28.K28Z023.datum859.root Elkies28.K28Z023.datum860.root Elkies28.K28Z023.datum861.root
    71276 71277 71278
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum859 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum859 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum859 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum859 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum859 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71276, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum860 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum860 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum860 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum860 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum860 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71277, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum861 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum861 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum861 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum861 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum861 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71278, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145542) =
      [(71276, 2), (71277, 2), (71278, 2)])

/-- Fully split scalar CSR row 145543, above 901811. -/
theorem row_145543 : ordinaryPi (FullData.A.row (145543 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 901811) := ⟨Elkies28.K28Z023.datum867.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145543 : Fin 149155) 901811
    Elkies28.K28Z023.datum867.translatedRoot Elkies28.K28Z023.datum868.translatedRoot Elkies28.K28Z023.datum869.translatedRoot
    Elkies28.K28Z023.datum867.exponent Elkies28.K28Z023.datum868.exponent Elkies28.K28Z023.datum869.exponent
    Elkies28.K28Z023.datum867.root Elkies28.K28Z023.datum868.root Elkies28.K28Z023.datum869.root
    71284 71285 71286
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum867 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum867 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum867 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum867 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum867 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71284, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum868 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum868 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum868 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum868 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum868 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71285, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum869 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum869 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum869 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum869 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum869 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71286, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145543) =
      [(71284, 2), (71285, 2), (71286, 2)])

/-- Fully split scalar CSR row 145544, above 901841. -/
theorem row_145544 : ordinaryPi (FullData.A.row (145544 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 901841) := ⟨Elkies28.K28Z023.datum870.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145544 : Fin 149155) 901841
    Elkies28.K28Z023.datum870.translatedRoot Elkies28.K28Z023.datum871.translatedRoot Elkies28.K28Z023.datum872.translatedRoot
    Elkies28.K28Z023.datum870.exponent Elkies28.K28Z023.datum871.exponent Elkies28.K28Z023.datum872.exponent
    Elkies28.K28Z023.datum870.root Elkies28.K28Z023.datum871.root Elkies28.K28Z023.datum872.root
    71287 71288 71289
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum870 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum870 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum870 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum870 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum870 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71287, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum871 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum871 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum871 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum871 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum871 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71288, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum872 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum872 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum872 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum872 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum872 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71289, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145544) =
      [(71287, 2), (71288, 2), (71289, 2)])

/-- Fully split scalar CSR row 145545, above 901973. -/
theorem row_145545 : ordinaryPi (FullData.A.row (145545 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 901973) := ⟨Elkies28.K28Z023.datum879.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145545 : Fin 149155) 901973
    Elkies28.K28Z023.datum879.translatedRoot Elkies28.K28Z023.datum880.translatedRoot Elkies28.K28Z023.datum881.translatedRoot
    Elkies28.K28Z023.datum879.exponent Elkies28.K28Z023.datum880.exponent Elkies28.K28Z023.datum881.exponent
    Elkies28.K28Z023.datum879.root Elkies28.K28Z023.datum880.root Elkies28.K28Z023.datum881.root
    71296 71297 71298
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum879 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum879 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum879 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum879 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum879 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71296, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum880 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum880 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum880 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum880 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum880 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71297, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum881 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum881 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum881 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum881 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum881 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71298, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145545) =
      [(71296, 2), (71297, 2), (71298, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
