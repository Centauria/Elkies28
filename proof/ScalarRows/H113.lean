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
/-- Fully split scalar CSR row 144946, above 854617. -/
theorem row_144946 : ordinaryPi (FullData.A.row (144946 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 854617) := ⟨Elkies28.K28Z020.datum353.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144946 : Fin 149155) 854617
    Elkies28.K28Z020.datum353.translatedRoot Elkies28.K28Z020.datum354.translatedRoot Elkies28.K28Z020.datum355.translatedRoot
    Elkies28.K28Z020.datum353.exponent Elkies28.K28Z020.datum354.exponent Elkies28.K28Z020.datum355.exponent
    Elkies28.K28Z020.datum353.root Elkies28.K28Z020.datum354.root Elkies28.K28Z020.datum355.root
    67770 67771 67772
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum353 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum353 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum353 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67770, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum354 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum354 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum354 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67771, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum355 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum355 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum355 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67772, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144946) =
      [(67770, 2), (67771, 2), (67772, 2)])

/-- Fully split scalar CSR row 144947, above 854621. -/
theorem row_144947 : ordinaryPi (FullData.A.row (144947 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 854621) := ⟨Elkies28.K28Z020.datum356.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144947 : Fin 149155) 854621
    Elkies28.K28Z020.datum356.translatedRoot Elkies28.K28Z020.datum357.translatedRoot Elkies28.K28Z020.datum358.translatedRoot
    Elkies28.K28Z020.datum356.exponent Elkies28.K28Z020.datum357.exponent Elkies28.K28Z020.datum358.exponent
    Elkies28.K28Z020.datum356.root Elkies28.K28Z020.datum357.root Elkies28.K28Z020.datum358.root
    67773 67774 67775
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum356 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum356 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum356 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67773, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum357 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum357 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum357 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67774, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum358 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum358 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum358 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67775, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144947) =
      [(67773, 2), (67774, 2), (67775, 2)])

/-- Fully split scalar CSR row 144948, above 855191. -/
theorem row_144948 : ordinaryPi (FullData.A.row (144948 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 855191) := ⟨Elkies28.K28Z020.datum384.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144948 : Fin 149155) 855191
    Elkies28.K28Z020.datum384.translatedRoot Elkies28.K28Z020.datum385.translatedRoot Elkies28.K28Z020.datum386.translatedRoot
    Elkies28.K28Z020.datum384.exponent Elkies28.K28Z020.datum385.exponent Elkies28.K28Z020.datum386.exponent
    Elkies28.K28Z020.datum384.root Elkies28.K28Z020.datum385.root Elkies28.K28Z020.datum386.root
    67801 67802 67803
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum384 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum384 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum384 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67801, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum385 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum385 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum385 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67802, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum386 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum386 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum386 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67803, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144948) =
      [(67801, 2), (67802, 2), (67803, 2)])

/-- Fully split scalar CSR row 144949, above 855293. -/
theorem row_144949 : ordinaryPi (FullData.A.row (144949 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 855293) := ⟨Elkies28.K28Z020.datum393.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144949 : Fin 149155) 855293
    Elkies28.K28Z020.datum393.translatedRoot Elkies28.K28Z020.datum394.translatedRoot Elkies28.K28Z020.datum395.translatedRoot
    Elkies28.K28Z020.datum393.exponent Elkies28.K28Z020.datum394.exponent Elkies28.K28Z020.datum395.exponent
    Elkies28.K28Z020.datum393.root Elkies28.K28Z020.datum394.root Elkies28.K28Z020.datum395.root
    67810 67811 67812
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum393 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum393 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum393 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67810, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum394 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum394 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum394 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67811, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum395 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum395 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum395 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67812, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144949) =
      [(67810, 2), (67811, 2), (67812, 2)])

/-- Fully split scalar CSR row 144950, above 855317. -/
theorem row_144950 : ordinaryPi (FullData.A.row (144950 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 855317) := ⟨Elkies28.K28Z020.datum398.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144950 : Fin 149155) 855317
    Elkies28.K28Z020.datum398.translatedRoot Elkies28.K28Z020.datum399.translatedRoot Elkies28.K28Z020.datum400.translatedRoot
    Elkies28.K28Z020.datum398.exponent Elkies28.K28Z020.datum399.exponent Elkies28.K28Z020.datum400.exponent
    Elkies28.K28Z020.datum398.root Elkies28.K28Z020.datum399.root Elkies28.K28Z020.datum400.root
    67815 67816 67817
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum398 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum398 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum398 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67815, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum399 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum399 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum399 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67816, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum400 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum400 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum400 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum400 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum400 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67817, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144950) =
      [(67815, 2), (67816, 2), (67817, 2)])

/-- Fully split scalar CSR row 144951, above 855391. -/
theorem row_144951 : ordinaryPi (FullData.A.row (144951 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 855391) := ⟨Elkies28.K28Z020.datum405.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144951 : Fin 149155) 855391
    Elkies28.K28Z020.datum405.translatedRoot Elkies28.K28Z020.datum406.translatedRoot Elkies28.K28Z020.datum407.translatedRoot
    Elkies28.K28Z020.datum405.exponent Elkies28.K28Z020.datum406.exponent Elkies28.K28Z020.datum407.exponent
    Elkies28.K28Z020.datum405.root Elkies28.K28Z020.datum406.root Elkies28.K28Z020.datum407.root
    67822 67823 67824
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum405 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum405 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum405 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum405 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum405 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67822, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum406 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum406 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum406 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum406 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum406 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67823, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum407 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum407 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum407 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum407 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum407 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67824, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144951) =
      [(67822, 2), (67823, 2), (67824, 2)])

/-- Fully split scalar CSR row 144952, above 855499. -/
theorem row_144952 : ordinaryPi (FullData.A.row (144952 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 855499) := ⟨Elkies28.K28Z020.datum415.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144952 : Fin 149155) 855499
    Elkies28.K28Z020.datum415.translatedRoot Elkies28.K28Z020.datum416.translatedRoot Elkies28.K28Z020.datum417.translatedRoot
    Elkies28.K28Z020.datum415.exponent Elkies28.K28Z020.datum416.exponent Elkies28.K28Z020.datum417.exponent
    Elkies28.K28Z020.datum415.root Elkies28.K28Z020.datum416.root Elkies28.K28Z020.datum417.root
    67832 67833 67834
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum415 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum415 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum415 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum415 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum415 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67832, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum416 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum416 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum416 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum416 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum416 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum417 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum417 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum417 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum417 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum417 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67834, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144952) =
      [(67832, 2), (67833, 2), (67834, 2)])

/-- Fully split scalar CSR row 144953, above 855521. -/
theorem row_144953 : ordinaryPi (FullData.A.row (144953 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 855521) := ⟨Elkies28.K28Z020.datum419.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144953 : Fin 149155) 855521
    Elkies28.K28Z020.datum419.translatedRoot Elkies28.K28Z020.datum420.translatedRoot Elkies28.K28Z020.datum421.translatedRoot
    Elkies28.K28Z020.datum419.exponent Elkies28.K28Z020.datum420.exponent Elkies28.K28Z020.datum421.exponent
    Elkies28.K28Z020.datum419.root Elkies28.K28Z020.datum420.root Elkies28.K28Z020.datum421.root
    67836 67837 67838
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum419 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum419 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum419 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum419 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum419 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67836, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum420 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum420 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum420 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum420 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum420 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67837, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum421 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum421 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum421 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum421 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum421 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67838, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144953) =
      [(67836, 2), (67837, 2), (67838, 2)])

/-- Fully split scalar CSR row 144954, above 855527. -/
theorem row_144954 : ordinaryPi (FullData.A.row (144954 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 855527) := ⟨Elkies28.K28Z020.datum422.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144954 : Fin 149155) 855527
    Elkies28.K28Z020.datum422.translatedRoot Elkies28.K28Z020.datum423.translatedRoot Elkies28.K28Z020.datum424.translatedRoot
    Elkies28.K28Z020.datum422.exponent Elkies28.K28Z020.datum423.exponent Elkies28.K28Z020.datum424.exponent
    Elkies28.K28Z020.datum422.root Elkies28.K28Z020.datum423.root Elkies28.K28Z020.datum424.root
    67839 67840 67841
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum422 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum422 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum422 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum422 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum422 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67839, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum423 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum423 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum423 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum423 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum423 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67840, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum424 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum424 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum424 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum424 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum424 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67841, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144954) =
      [(67839, 2), (67840, 2), (67841, 2)])

/-- Fully split scalar CSR row 144955, above 855601. -/
theorem row_144955 : ordinaryPi (FullData.A.row (144955 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 855601) := ⟨Elkies28.K28Z020.datum426.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144955 : Fin 149155) 855601
    Elkies28.K28Z020.datum426.translatedRoot Elkies28.K28Z020.datum427.translatedRoot Elkies28.K28Z020.datum428.translatedRoot
    Elkies28.K28Z020.datum426.exponent Elkies28.K28Z020.datum427.exponent Elkies28.K28Z020.datum428.exponent
    Elkies28.K28Z020.datum426.root Elkies28.K28Z020.datum427.root Elkies28.K28Z020.datum428.root
    67843 67844 67845
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum426 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum426 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum426 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum426 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum426 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67843, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum427 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum427 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum427 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum427 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum427 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67844, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum428 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum428 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum428 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum428 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum428 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67845, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144955) =
      [(67843, 2), (67844, 2), (67845, 2)])

/-- Fully split scalar CSR row 144956, above 855607. -/
theorem row_144956 : ordinaryPi (FullData.A.row (144956 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 855607) := ⟨Elkies28.K28Z020.datum429.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144956 : Fin 149155) 855607
    Elkies28.K28Z020.datum429.translatedRoot Elkies28.K28Z020.datum430.translatedRoot Elkies28.K28Z020.datum431.translatedRoot
    Elkies28.K28Z020.datum429.exponent Elkies28.K28Z020.datum430.exponent Elkies28.K28Z020.datum431.exponent
    Elkies28.K28Z020.datum429.root Elkies28.K28Z020.datum430.root Elkies28.K28Z020.datum431.root
    67846 67847 67848
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum429 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum429 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum429 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum429 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum429 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67846, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum430 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum430 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum430 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum430 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum430 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67847, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum431 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum431 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum431 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum431 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum431 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67848, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144956) =
      [(67846, 2), (67847, 2), (67848, 2)])

/-- Fully split scalar CSR row 144957, above 855619. -/
theorem row_144957 : ordinaryPi (FullData.A.row (144957 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 855619) := ⟨Elkies28.K28Z020.datum432.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144957 : Fin 149155) 855619
    Elkies28.K28Z020.datum432.translatedRoot Elkies28.K28Z020.datum433.translatedRoot Elkies28.K28Z020.datum434.translatedRoot
    Elkies28.K28Z020.datum432.exponent Elkies28.K28Z020.datum433.exponent Elkies28.K28Z020.datum434.exponent
    Elkies28.K28Z020.datum432.root Elkies28.K28Z020.datum433.root Elkies28.K28Z020.datum434.root
    67849 67850 67851
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum432 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum432 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum432 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum432 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum432 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum433 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum433 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum433 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum433 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum433 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67850, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum434 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum434 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum434 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum434 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum434 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67851, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144957) =
      [(67849, 2), (67850, 2), (67851, 2)])

/-- Fully split scalar CSR row 144958, above 855731. -/
theorem row_144958 : ordinaryPi (FullData.A.row (144958 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 855731) := ⟨Elkies28.K28Z020.datum441.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144958 : Fin 149155) 855731
    Elkies28.K28Z020.datum441.translatedRoot Elkies28.K28Z020.datum442.translatedRoot Elkies28.K28Z020.datum443.translatedRoot
    Elkies28.K28Z020.datum441.exponent Elkies28.K28Z020.datum442.exponent Elkies28.K28Z020.datum443.exponent
    Elkies28.K28Z020.datum441.root Elkies28.K28Z020.datum442.root Elkies28.K28Z020.datum443.root
    67858 67859 67860
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum441 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum441 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum441 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum441 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum441 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum442 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum442 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum442 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum442 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum442 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67859, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum443 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum443 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum443 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum443 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum443 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67860, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144958) =
      [(67858, 2), (67859, 2), (67860, 2)])

/-- Fully split scalar CSR row 144959, above 855737. -/
theorem row_144959 : ordinaryPi (FullData.A.row (144959 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 855737) := ⟨Elkies28.K28Z020.datum445.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144959 : Fin 149155) 855737
    Elkies28.K28Z020.datum445.translatedRoot Elkies28.K28Z020.datum446.translatedRoot Elkies28.K28Z020.datum447.translatedRoot
    Elkies28.K28Z020.datum445.exponent Elkies28.K28Z020.datum446.exponent Elkies28.K28Z020.datum447.exponent
    Elkies28.K28Z020.datum445.root Elkies28.K28Z020.datum446.root Elkies28.K28Z020.datum447.root
    67862 67863 67864
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum445 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum445 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum445 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum445 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum445 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67862, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum446 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum446 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum446 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum446 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum446 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67863, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum447 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum447 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum447 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum447 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum447 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67864, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144959) =
      [(67862, 2), (67863, 2), (67864, 2)])

/-- Fully split scalar CSR row 144960, above 855739. -/
theorem row_144960 : ordinaryPi (FullData.A.row (144960 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 855739) := ⟨Elkies28.K28Z020.datum448.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144960 : Fin 149155) 855739
    Elkies28.K28Z020.datum448.translatedRoot Elkies28.K28Z020.datum449.translatedRoot Elkies28.K28Z020.datum450.translatedRoot
    Elkies28.K28Z020.datum448.exponent Elkies28.K28Z020.datum449.exponent Elkies28.K28Z020.datum450.exponent
    Elkies28.K28Z020.datum448.root Elkies28.K28Z020.datum449.root Elkies28.K28Z020.datum450.root
    67865 67866 67867
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum448 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum448 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum448 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum448 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum448 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67865, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum449 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum449 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum449 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum449 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum449 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67866, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum450 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum450 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum450 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum450 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum450 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67867, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144960) =
      [(67865, 2), (67866, 2), (67867, 2)])

/-- Fully split scalar CSR row 144961, above 855781. -/
theorem row_144961 : ordinaryPi (FullData.A.row (144961 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 855781) := ⟨Elkies28.K28Z020.datum451.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144961 : Fin 149155) 855781
    Elkies28.K28Z020.datum451.translatedRoot Elkies28.K28Z020.datum452.translatedRoot Elkies28.K28Z020.datum453.translatedRoot
    Elkies28.K28Z020.datum451.exponent Elkies28.K28Z020.datum452.exponent Elkies28.K28Z020.datum453.exponent
    Elkies28.K28Z020.datum451.root Elkies28.K28Z020.datum452.root Elkies28.K28Z020.datum453.root
    67868 67869 67870
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum451 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum451 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum451 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum451 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum451 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67868, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum452 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum452 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum452 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum452 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum452 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67869, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum453 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum453 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum453 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum453 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum453 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67870, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144961) =
      [(67868, 2), (67869, 2), (67870, 2)])

/-- Fully split scalar CSR row 144962, above 855901. -/
theorem row_144962 : ordinaryPi (FullData.A.row (144962 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 855901) := ⟨Elkies28.K28Z020.datum458.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144962 : Fin 149155) 855901
    Elkies28.K28Z020.datum458.translatedRoot Elkies28.K28Z020.datum459.translatedRoot Elkies28.K28Z020.datum460.translatedRoot
    Elkies28.K28Z020.datum458.exponent Elkies28.K28Z020.datum459.exponent Elkies28.K28Z020.datum460.exponent
    Elkies28.K28Z020.datum458.root Elkies28.K28Z020.datum459.root Elkies28.K28Z020.datum460.root
    67875 67876 67877
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum458 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum458 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum458 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum458 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum458 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67875, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum459 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum459 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum459 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum459 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum459 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67876, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum460 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum460 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum460 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum460 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum460 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67877, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144962) =
      [(67875, 2), (67876, 2), (67877, 2)])

/-- Fully split scalar CSR row 144963, above 856117. -/
theorem row_144963 : ordinaryPi (FullData.A.row (144963 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 856117) := ⟨Elkies28.K28Z020.datum470.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144963 : Fin 149155) 856117
    Elkies28.K28Z020.datum470.translatedRoot Elkies28.K28Z020.datum471.translatedRoot Elkies28.K28Z020.datum472.translatedRoot
    Elkies28.K28Z020.datum470.exponent Elkies28.K28Z020.datum471.exponent Elkies28.K28Z020.datum472.exponent
    Elkies28.K28Z020.datum470.root Elkies28.K28Z020.datum471.root Elkies28.K28Z020.datum472.root
    67887 67888 67889
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum470 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum470 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum470 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum470 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum470 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67887, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum471 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum471 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum471 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum471 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum471 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67888, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum472 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum472 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum472 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum472 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum472 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67889, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144963) =
      [(67887, 2), (67888, 2), (67889, 2)])

/-- Fully split scalar CSR row 144964, above 856133. -/
theorem row_144964 : ordinaryPi (FullData.A.row (144964 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 856133) := ⟨Elkies28.K28Z020.datum473.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144964 : Fin 149155) 856133
    Elkies28.K28Z020.datum473.translatedRoot Elkies28.K28Z020.datum474.translatedRoot Elkies28.K28Z020.datum475.translatedRoot
    Elkies28.K28Z020.datum473.exponent Elkies28.K28Z020.datum474.exponent Elkies28.K28Z020.datum475.exponent
    Elkies28.K28Z020.datum473.root Elkies28.K28Z020.datum474.root Elkies28.K28Z020.datum475.root
    67890 67891 67892
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum473 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum473 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum473 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum473 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum473 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67890, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum474 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum474 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum474 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum474 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum474 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67891, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum475 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum475 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum475 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum475 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum475 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67892, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144964) =
      [(67890, 2), (67891, 2), (67892, 2)])

/-- Fully split scalar CSR row 144965, above 856169. -/
theorem row_144965 : ordinaryPi (FullData.A.row (144965 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 856169) := ⟨Elkies28.K28Z020.datum479.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144965 : Fin 149155) 856169
    Elkies28.K28Z020.datum479.translatedRoot Elkies28.K28Z020.datum480.translatedRoot Elkies28.K28Z020.datum481.translatedRoot
    Elkies28.K28Z020.datum479.exponent Elkies28.K28Z020.datum480.exponent Elkies28.K28Z020.datum481.exponent
    Elkies28.K28Z020.datum479.root Elkies28.K28Z020.datum480.root Elkies28.K28Z020.datum481.root
    67896 67897 67898
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum479 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum479 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum479 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum479 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum479 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67896, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum480 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum480 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum480 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum480 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum480 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67897, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum481 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum481 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum481 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum481 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum481 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67898, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144965) =
      [(67896, 2), (67897, 2), (67898, 2)])

/-- Fully split scalar CSR row 144966, above 856249. -/
theorem row_144966 : ordinaryPi (FullData.A.row (144966 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 856249) := ⟨Elkies28.K28Z020.datum486.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144966 : Fin 149155) 856249
    Elkies28.K28Z020.datum486.translatedRoot Elkies28.K28Z020.datum487.translatedRoot Elkies28.K28Z020.datum488.translatedRoot
    Elkies28.K28Z020.datum486.exponent Elkies28.K28Z020.datum487.exponent Elkies28.K28Z020.datum488.exponent
    Elkies28.K28Z020.datum486.root Elkies28.K28Z020.datum487.root Elkies28.K28Z020.datum488.root
    67903 67904 67905
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum486 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum486 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum486 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum486 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum486 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67903, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum487 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum487 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum487 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum487 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum487 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67904, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum488 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum488 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum488 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum488 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum488 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67905, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144966) =
      [(67903, 2), (67904, 2), (67905, 2)])

/-- Fully split scalar CSR row 144967, above 856333. -/
theorem row_144967 : ordinaryPi (FullData.A.row (144967 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 856333) := ⟨Elkies28.K28Z020.datum492.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144967 : Fin 149155) 856333
    Elkies28.K28Z020.datum492.translatedRoot Elkies28.K28Z020.datum493.translatedRoot Elkies28.K28Z020.datum494.translatedRoot
    Elkies28.K28Z020.datum492.exponent Elkies28.K28Z020.datum493.exponent Elkies28.K28Z020.datum494.exponent
    Elkies28.K28Z020.datum492.root Elkies28.K28Z020.datum493.root Elkies28.K28Z020.datum494.root
    67909 67910 67911
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum492 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum492 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum492 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum492 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum492 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67909, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum493 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum493 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum493 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum493 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum493 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67910, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum494 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum494 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum494 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum494 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum494 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67911, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144967) =
      [(67909, 2), (67910, 2), (67911, 2)])

/-- Fully split scalar CSR row 144968, above 856381. -/
theorem row_144968 : ordinaryPi (FullData.A.row (144968 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 856381) := ⟨Elkies28.K28Z020.datum497.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144968 : Fin 149155) 856381
    Elkies28.K28Z020.datum497.translatedRoot Elkies28.K28Z020.datum498.translatedRoot Elkies28.K28Z020.datum499.translatedRoot
    Elkies28.K28Z020.datum497.exponent Elkies28.K28Z020.datum498.exponent Elkies28.K28Z020.datum499.exponent
    Elkies28.K28Z020.datum497.root Elkies28.K28Z020.datum498.root Elkies28.K28Z020.datum499.root
    67914 67915 67916
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum497 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum497 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum497 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum497 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum497 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67914, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum498 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum498 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum498 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum498 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum498 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67915, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum499 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum499 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum499 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum499 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum499 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67916, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144968) =
      [(67914, 2), (67915, 2), (67916, 2)])

/-- Fully split scalar CSR row 144969, above 856549. -/
theorem row_144969 : ordinaryPi (FullData.A.row (144969 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 856549) := ⟨Elkies28.K28Z020.datum511.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144969 : Fin 149155) 856549
    Elkies28.K28Z020.datum511.translatedRoot Elkies28.K28Z020.datum512.translatedRoot Elkies28.K28Z020.datum513.translatedRoot
    Elkies28.K28Z020.datum511.exponent Elkies28.K28Z020.datum512.exponent Elkies28.K28Z020.datum513.exponent
    Elkies28.K28Z020.datum511.root Elkies28.K28Z020.datum512.root Elkies28.K28Z020.datum513.root
    67928 67929 67930
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum511 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum511 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum511 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum511 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum511 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67928, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum512 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum512 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum512 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum512 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum512 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67929, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum513 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum513 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum513 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum513 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum513 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67930, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144969) =
      [(67928, 2), (67929, 2), (67930, 2)])

/-- Fully split scalar CSR row 144970, above 856699. -/
theorem row_144970 : ordinaryPi (FullData.A.row (144970 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 856699) := ⟨Elkies28.K28Z020.datum518.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144970 : Fin 149155) 856699
    Elkies28.K28Z020.datum518.translatedRoot Elkies28.K28Z020.datum519.translatedRoot Elkies28.K28Z020.datum520.translatedRoot
    Elkies28.K28Z020.datum518.exponent Elkies28.K28Z020.datum519.exponent Elkies28.K28Z020.datum520.exponent
    Elkies28.K28Z020.datum518.root Elkies28.K28Z020.datum519.root Elkies28.K28Z020.datum520.root
    67935 67936 67937
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum518 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum518 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum518 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum518 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum518 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67935, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum519 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum519 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum519 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum519 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum519 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67936, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum520 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum520 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum520 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum520 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum520 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67937, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144970) =
      [(67935, 2), (67936, 2), (67937, 2)])

/-- Fully split scalar CSR row 144971, above 856717. -/
theorem row_144971 : ordinaryPi (FullData.A.row (144971 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 856717) := ⟨Elkies28.K28Z020.datum522.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144971 : Fin 149155) 856717
    Elkies28.K28Z020.datum522.translatedRoot Elkies28.K28Z020.datum523.translatedRoot Elkies28.K28Z020.datum524.translatedRoot
    Elkies28.K28Z020.datum522.exponent Elkies28.K28Z020.datum523.exponent Elkies28.K28Z020.datum524.exponent
    Elkies28.K28Z020.datum522.root Elkies28.K28Z020.datum523.root Elkies28.K28Z020.datum524.root
    67939 67940 67941
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum522 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum522 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum522 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum522 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum522 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67939, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum523 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum523 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum523 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum523 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum523 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67940, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum524 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum524 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum524 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum524 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum524 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67941, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144971) =
      [(67939, 2), (67940, 2), (67941, 2)])

/-- Fully split scalar CSR row 144972, above 856787. -/
theorem row_144972 : ordinaryPi (FullData.A.row (144972 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 856787) := ⟨Elkies28.K28Z020.datum527.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144972 : Fin 149155) 856787
    Elkies28.K28Z020.datum527.translatedRoot Elkies28.K28Z020.datum528.translatedRoot Elkies28.K28Z020.datum529.translatedRoot
    Elkies28.K28Z020.datum527.exponent Elkies28.K28Z020.datum528.exponent Elkies28.K28Z020.datum529.exponent
    Elkies28.K28Z020.datum527.root Elkies28.K28Z020.datum528.root Elkies28.K28Z020.datum529.root
    67944 67945 67946
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum527 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum527 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum527 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum527 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum527 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67944, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum528 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum528 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum528 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum528 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum528 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67945, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum529 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum529 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum529 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum529 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum529 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67946, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144972) =
      [(67944, 2), (67945, 2), (67946, 2)])

/-- Fully split scalar CSR row 144973, above 856897. -/
theorem row_144973 : ordinaryPi (FullData.A.row (144973 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 856897) := ⟨Elkies28.K28Z020.datum536.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144973 : Fin 149155) 856897
    Elkies28.K28Z020.datum536.translatedRoot Elkies28.K28Z020.datum537.translatedRoot Elkies28.K28Z020.datum538.translatedRoot
    Elkies28.K28Z020.datum536.exponent Elkies28.K28Z020.datum537.exponent Elkies28.K28Z020.datum538.exponent
    Elkies28.K28Z020.datum536.root Elkies28.K28Z020.datum537.root Elkies28.K28Z020.datum538.root
    67953 67954 67955
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum536 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum536 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum536 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum536 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum536 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67953, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum537 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum537 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum537 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum537 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum537 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67954, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum538 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum538 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum538 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum538 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum538 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67955, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144973) =
      [(67953, 2), (67954, 2), (67955, 2)])

/-- Fully split scalar CSR row 144974, above 857039. -/
theorem row_144974 : ordinaryPi (FullData.A.row (144974 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 857039) := ⟨Elkies28.K28Z020.datum547.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144974 : Fin 149155) 857039
    Elkies28.K28Z020.datum547.translatedRoot Elkies28.K28Z020.datum548.translatedRoot Elkies28.K28Z020.datum549.translatedRoot
    Elkies28.K28Z020.datum547.exponent Elkies28.K28Z020.datum548.exponent Elkies28.K28Z020.datum549.exponent
    Elkies28.K28Z020.datum547.root Elkies28.K28Z020.datum548.root Elkies28.K28Z020.datum549.root
    67964 67965 67966
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum547 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum547 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum547 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum547 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum547 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67964, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum548 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum548 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum548 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum548 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum548 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67965, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum549 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum549 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum549 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum549 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum549 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67966, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144974) =
      [(67964, 2), (67965, 2), (67966, 2)])

/-- Fully split scalar CSR row 144975, above 857333. -/
theorem row_144975 : ordinaryPi (FullData.A.row (144975 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 857333) := ⟨Elkies28.K28Z020.datum564.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144975 : Fin 149155) 857333
    Elkies28.K28Z020.datum564.translatedRoot Elkies28.K28Z020.datum565.translatedRoot Elkies28.K28Z020.datum566.translatedRoot
    Elkies28.K28Z020.datum564.exponent Elkies28.K28Z020.datum565.exponent Elkies28.K28Z020.datum566.exponent
    Elkies28.K28Z020.datum564.root Elkies28.K28Z020.datum565.root Elkies28.K28Z020.datum566.root
    67981 67982 67983
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum564 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum564 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum564 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum564 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum564 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67981, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum565 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum565 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum565 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum565 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum565 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67982, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum566 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum566 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum566 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum566 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum566 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67983, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144975) =
      [(67981, 2), (67982, 2), (67983, 2)])

/-- Fully split scalar CSR row 144976, above 857459. -/
theorem row_144976 : ordinaryPi (FullData.A.row (144976 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 857459) := ⟨Elkies28.K28Z020.datum571.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144976 : Fin 149155) 857459
    Elkies28.K28Z020.datum571.translatedRoot Elkies28.K28Z020.datum572.translatedRoot Elkies28.K28Z020.datum573.translatedRoot
    Elkies28.K28Z020.datum571.exponent Elkies28.K28Z020.datum572.exponent Elkies28.K28Z020.datum573.exponent
    Elkies28.K28Z020.datum571.root Elkies28.K28Z020.datum572.root Elkies28.K28Z020.datum573.root
    67988 67989 67990
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum571 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum571 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum571 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum571 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum571 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum572 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum572 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum572 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum572 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum572 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67989, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum573 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum573 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum573 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum573 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum573 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67990, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144976) =
      [(67988, 2), (67989, 2), (67990, 2)])

/-- Fully split scalar CSR row 144977, above 857653. -/
theorem row_144977 : ordinaryPi (FullData.A.row (144977 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 857653) := ⟨Elkies28.K28Z020.datum581.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144977 : Fin 149155) 857653
    Elkies28.K28Z020.datum581.translatedRoot Elkies28.K28Z020.datum582.translatedRoot Elkies28.K28Z020.datum583.translatedRoot
    Elkies28.K28Z020.datum581.exponent Elkies28.K28Z020.datum582.exponent Elkies28.K28Z020.datum583.exponent
    Elkies28.K28Z020.datum581.root Elkies28.K28Z020.datum582.root Elkies28.K28Z020.datum583.root
    67998 67999 68000
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum581 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum581 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum581 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum581 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum581 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67998, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum582 ∈ Elkies28.K28C339.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum582 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum582 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum582 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum582 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67999, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum583 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum583 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum583 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum583 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum583 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68000, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144977) =
      [(67998, 2), (67999, 2), (68000, 2)])

/-- Fully split scalar CSR row 144978, above 857671. -/
theorem row_144978 : ordinaryPi (FullData.A.row (144978 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 857671) := ⟨Elkies28.K28Z020.datum584.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144978 : Fin 149155) 857671
    Elkies28.K28Z020.datum584.translatedRoot Elkies28.K28Z020.datum585.translatedRoot Elkies28.K28Z020.datum586.translatedRoot
    Elkies28.K28Z020.datum584.exponent Elkies28.K28Z020.datum585.exponent Elkies28.K28Z020.datum586.exponent
    Elkies28.K28Z020.datum584.root Elkies28.K28Z020.datum585.root Elkies28.K28Z020.datum586.root
    68001 68002 68003
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum584 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum584 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum584 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum584 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum584 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68001, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum585 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum585 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum585 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum585 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum585 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68002, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum586 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum586 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum586 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum586 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum586 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68003, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144978) =
      [(68001, 2), (68002, 2), (68003, 2)])

/-- Fully split scalar CSR row 144979, above 857687. -/
theorem row_144979 : ordinaryPi (FullData.A.row (144979 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 857687) := ⟨Elkies28.K28Z020.datum587.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144979 : Fin 149155) 857687
    Elkies28.K28Z020.datum587.translatedRoot Elkies28.K28Z020.datum588.translatedRoot Elkies28.K28Z020.datum589.translatedRoot
    Elkies28.K28Z020.datum587.exponent Elkies28.K28Z020.datum588.exponent Elkies28.K28Z020.datum589.exponent
    Elkies28.K28Z020.datum587.root Elkies28.K28Z020.datum588.root Elkies28.K28Z020.datum589.root
    68004 68005 68006
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum587 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum587 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum587 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum587 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum587 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68004, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum588 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum588 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum588 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum588 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum588 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68005, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum589 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum589 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum589 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum589 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum589 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68006, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144979) =
      [(68004, 2), (68005, 2), (68006, 2)])

/-- Fully split scalar CSR row 144980, above 857713. -/
theorem row_144980 : ordinaryPi (FullData.A.row (144980 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 857713) := ⟨Elkies28.K28Z020.datum591.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144980 : Fin 149155) 857713
    Elkies28.K28Z020.datum591.translatedRoot Elkies28.K28Z020.datum592.translatedRoot Elkies28.K28Z020.datum593.translatedRoot
    Elkies28.K28Z020.datum591.exponent Elkies28.K28Z020.datum592.exponent Elkies28.K28Z020.datum593.exponent
    Elkies28.K28Z020.datum591.root Elkies28.K28Z020.datum592.root Elkies28.K28Z020.datum593.root
    68008 68009 68010
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum591 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum591 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum591 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum591 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum591 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68008, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum592 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum592 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum592 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum592 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum592 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68009, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum593 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum593 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum593 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum593 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum593 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68010, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144980) =
      [(68008, 2), (68009, 2), (68010, 2)])

/-- Fully split scalar CSR row 144981, above 857873. -/
theorem row_144981 : ordinaryPi (FullData.A.row (144981 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 857873) := ⟨Elkies28.K28Z020.datum602.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144981 : Fin 149155) 857873
    Elkies28.K28Z020.datum602.translatedRoot Elkies28.K28Z020.datum603.translatedRoot Elkies28.K28Z020.datum604.translatedRoot
    Elkies28.K28Z020.datum602.exponent Elkies28.K28Z020.datum603.exponent Elkies28.K28Z020.datum604.exponent
    Elkies28.K28Z020.datum602.root Elkies28.K28Z020.datum603.root Elkies28.K28Z020.datum604.root
    68019 68020 68021
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum602 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum602 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum602 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum602 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum602 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68019, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum603 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum603 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum603 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum603 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum603 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68020, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum604 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum604 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum604 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum604 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum604 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68021, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144981) =
      [(68019, 2), (68020, 2), (68021, 2)])

/-- Fully split scalar CSR row 144982, above 857897. -/
theorem row_144982 : ordinaryPi (FullData.A.row (144982 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 857897) := ⟨Elkies28.K28Z020.datum605.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144982 : Fin 149155) 857897
    Elkies28.K28Z020.datum605.translatedRoot Elkies28.K28Z020.datum606.translatedRoot Elkies28.K28Z020.datum607.translatedRoot
    Elkies28.K28Z020.datum605.exponent Elkies28.K28Z020.datum606.exponent Elkies28.K28Z020.datum607.exponent
    Elkies28.K28Z020.datum605.root Elkies28.K28Z020.datum606.root Elkies28.K28Z020.datum607.root
    68022 68023 68024
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum605 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum605 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum605 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum605 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum605 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68022, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum606 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum606 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum606 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum606 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum606 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68023, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum607 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum607 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum607 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum607 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum607 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68024, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144982) =
      [(68022, 2), (68023, 2), (68024, 2)])

/-- Fully split scalar CSR row 144983, above 857959. -/
theorem row_144983 : ordinaryPi (FullData.A.row (144983 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 857959) := ⟨Elkies28.K28Z020.datum611.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144983 : Fin 149155) 857959
    Elkies28.K28Z020.datum611.translatedRoot Elkies28.K28Z020.datum612.translatedRoot Elkies28.K28Z020.datum613.translatedRoot
    Elkies28.K28Z020.datum611.exponent Elkies28.K28Z020.datum612.exponent Elkies28.K28Z020.datum613.exponent
    Elkies28.K28Z020.datum611.root Elkies28.K28Z020.datum612.root Elkies28.K28Z020.datum613.root
    68028 68029 68030
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum611 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum611 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum611 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum611 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum611 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68028, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum612 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum612 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum612 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum612 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum612 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68029, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum613 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum613 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum613 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum613 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum613 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68030, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144983) =
      [(68028, 2), (68029, 2), (68030, 2)])

/-- Fully split scalar CSR row 144984, above 858001. -/
theorem row_144984 : ordinaryPi (FullData.A.row (144984 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 858001) := ⟨Elkies28.K28Z020.datum615.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144984 : Fin 149155) 858001
    Elkies28.K28Z020.datum615.translatedRoot Elkies28.K28Z020.datum616.translatedRoot Elkies28.K28Z020.datum617.translatedRoot
    Elkies28.K28Z020.datum615.exponent Elkies28.K28Z020.datum616.exponent Elkies28.K28Z020.datum617.exponent
    Elkies28.K28Z020.datum615.root Elkies28.K28Z020.datum616.root Elkies28.K28Z020.datum617.root
    68032 68033 68034
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum615 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum615 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum615 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum615 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum615 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68032, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum616 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum616 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum616 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum616 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum616 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum617 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum617 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum617 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum617 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum617 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68034, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144984) =
      [(68032, 2), (68033, 2), (68034, 2)])

/-- Fully split scalar CSR row 144985, above 858103. -/
theorem row_144985 : ordinaryPi (FullData.A.row (144985 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 858103) := ⟨Elkies28.K28Z020.datum620.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144985 : Fin 149155) 858103
    Elkies28.K28Z020.datum620.translatedRoot Elkies28.K28Z020.datum621.translatedRoot Elkies28.K28Z020.datum622.translatedRoot
    Elkies28.K28Z020.datum620.exponent Elkies28.K28Z020.datum621.exponent Elkies28.K28Z020.datum622.exponent
    Elkies28.K28Z020.datum620.root Elkies28.K28Z020.datum621.root Elkies28.K28Z020.datum622.root
    68037 68038 68039
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum620 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum620 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum620 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum620 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum620 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68037, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum621 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum621 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum621 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum621 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum621 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68038, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum622 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum622 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum622 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum622 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum622 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68039, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144985) =
      [(68037, 2), (68038, 2), (68039, 2)])

/-- Fully split scalar CSR row 144986, above 858233. -/
theorem row_144986 : ordinaryPi (FullData.A.row (144986 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 858233) := ⟨Elkies28.K28Z020.datum629.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144986 : Fin 149155) 858233
    Elkies28.K28Z020.datum629.translatedRoot Elkies28.K28Z020.datum630.translatedRoot Elkies28.K28Z020.datum631.translatedRoot
    Elkies28.K28Z020.datum629.exponent Elkies28.K28Z020.datum630.exponent Elkies28.K28Z020.datum631.exponent
    Elkies28.K28Z020.datum629.root Elkies28.K28Z020.datum630.root Elkies28.K28Z020.datum631.root
    68046 68047 68048
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum629 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum629 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum629 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum629 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum629 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68046, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum630 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum630 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum630 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum630 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum630 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68047, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum631 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum631 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum631 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum631 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum631 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68048, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144986) =
      [(68046, 2), (68047, 2), (68048, 2)])

/-- Fully split scalar CSR row 144987, above 858259. -/
theorem row_144987 : ordinaryPi (FullData.A.row (144987 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 858259) := ⟨Elkies28.K28Z020.datum634.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144987 : Fin 149155) 858259
    Elkies28.K28Z020.datum634.translatedRoot Elkies28.K28Z020.datum635.translatedRoot Elkies28.K28Z020.datum636.translatedRoot
    Elkies28.K28Z020.datum634.exponent Elkies28.K28Z020.datum635.exponent Elkies28.K28Z020.datum636.exponent
    Elkies28.K28Z020.datum634.root Elkies28.K28Z020.datum635.root Elkies28.K28Z020.datum636.root
    68051 68052 68053
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum634 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum634 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum634 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum634 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum634 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68051, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum635 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum635 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum635 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum635 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum635 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68052, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum636 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum636 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum636 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum636 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum636 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68053, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144987) =
      [(68051, 2), (68052, 2), (68053, 2)])

/-- Fully split scalar CSR row 144988, above 858281. -/
theorem row_144988 : ordinaryPi (FullData.A.row (144988 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 858281) := ⟨Elkies28.K28Z020.datum638.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144988 : Fin 149155) 858281
    Elkies28.K28Z020.datum638.translatedRoot Elkies28.K28Z020.datum639.translatedRoot Elkies28.K28Z020.datum640.translatedRoot
    Elkies28.K28Z020.datum638.exponent Elkies28.K28Z020.datum639.exponent Elkies28.K28Z020.datum640.exponent
    Elkies28.K28Z020.datum638.root Elkies28.K28Z020.datum639.root Elkies28.K28Z020.datum640.root
    68055 68056 68057
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum638 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum638 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum638 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum638 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum638 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68055, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum639 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum639 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum639 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum639 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum639 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68056, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum640 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum640 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum640 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum640 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum640 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68057, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144988) =
      [(68055, 2), (68056, 2), (68057, 2)])

/-- Fully split scalar CSR row 144989, above 858311. -/
theorem row_144989 : ordinaryPi (FullData.A.row (144989 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 858311) := ⟨Elkies28.K28Z020.datum643.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144989 : Fin 149155) 858311
    Elkies28.K28Z020.datum643.translatedRoot Elkies28.K28Z020.datum644.translatedRoot Elkies28.K28Z020.datum645.translatedRoot
    Elkies28.K28Z020.datum643.exponent Elkies28.K28Z020.datum644.exponent Elkies28.K28Z020.datum645.exponent
    Elkies28.K28Z020.datum643.root Elkies28.K28Z020.datum644.root Elkies28.K28Z020.datum645.root
    68060 68061 68062
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum643 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum643 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum643 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum643 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum643 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68060, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum644 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum644 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum644 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum644 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum644 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68061, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum645 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum645 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum645 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum645 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum645 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68062, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144989) =
      [(68060, 2), (68061, 2), (68062, 2)])

/-- Fully split scalar CSR row 144990, above 858427. -/
theorem row_144990 : ordinaryPi (FullData.A.row (144990 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 858427) := ⟨Elkies28.K28Z020.datum648.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144990 : Fin 149155) 858427
    Elkies28.K28Z020.datum648.translatedRoot Elkies28.K28Z020.datum649.translatedRoot Elkies28.K28Z020.datum650.translatedRoot
    Elkies28.K28Z020.datum648.exponent Elkies28.K28Z020.datum649.exponent Elkies28.K28Z020.datum650.exponent
    Elkies28.K28Z020.datum648.root Elkies28.K28Z020.datum649.root Elkies28.K28Z020.datum650.root
    68065 68066 68067
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum648 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum648 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum648 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum648 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum648 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68065, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum649 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum649 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum649 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum649 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum649 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68066, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum650 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum650 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum650 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum650 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum650 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68067, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144990) =
      [(68065, 2), (68066, 2), (68067, 2)])

/-- Fully split scalar CSR row 144991, above 858457. -/
theorem row_144991 : ordinaryPi (FullData.A.row (144991 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 858457) := ⟨Elkies28.K28Z020.datum652.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144991 : Fin 149155) 858457
    Elkies28.K28Z020.datum652.translatedRoot Elkies28.K28Z020.datum653.translatedRoot Elkies28.K28Z020.datum654.translatedRoot
    Elkies28.K28Z020.datum652.exponent Elkies28.K28Z020.datum653.exponent Elkies28.K28Z020.datum654.exponent
    Elkies28.K28Z020.datum652.root Elkies28.K28Z020.datum653.root Elkies28.K28Z020.datum654.root
    68069 68070 68071
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum652 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum652 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum652 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum652 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum652 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68069, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum653 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum653 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum653 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum653 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum653 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum654 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum654 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum654 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum654 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum654 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68071, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144991) =
      [(68069, 2), (68070, 2), (68071, 2)])

/-- Fully split scalar CSR row 144992, above 858589. -/
theorem row_144992 : ordinaryPi (FullData.A.row (144992 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 858589) := ⟨Elkies28.K28Z020.datum660.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144992 : Fin 149155) 858589
    Elkies28.K28Z020.datum660.translatedRoot Elkies28.K28Z020.datum661.translatedRoot Elkies28.K28Z020.datum662.translatedRoot
    Elkies28.K28Z020.datum660.exponent Elkies28.K28Z020.datum661.exponent Elkies28.K28Z020.datum662.exponent
    Elkies28.K28Z020.datum660.root Elkies28.K28Z020.datum661.root Elkies28.K28Z020.datum662.root
    68077 68078 68079
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum660 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum660 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum660 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum660 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum660 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68077, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum661 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum661 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum661 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum661 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum661 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68078, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum662 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum662 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum662 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum662 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum662 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68079, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144992) =
      [(68077, 2), (68078, 2), (68079, 2)])

/-- Fully split scalar CSR row 144993, above 858691. -/
theorem row_144993 : ordinaryPi (FullData.A.row (144993 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 858691) := ⟨Elkies28.K28Z020.datum666.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144993 : Fin 149155) 858691
    Elkies28.K28Z020.datum666.translatedRoot Elkies28.K28Z020.datum667.translatedRoot Elkies28.K28Z020.datum668.translatedRoot
    Elkies28.K28Z020.datum666.exponent Elkies28.K28Z020.datum667.exponent Elkies28.K28Z020.datum668.exponent
    Elkies28.K28Z020.datum666.root Elkies28.K28Z020.datum667.root Elkies28.K28Z020.datum668.root
    68083 68084 68085
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum666 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum666 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum666 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum666 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum666 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68083, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum667 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum667 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum667 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum667 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum667 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68084, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum668 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum668 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum668 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum668 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum668 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68085, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144993) =
      [(68083, 2), (68084, 2), (68085, 2)])

/-- Fully split scalar CSR row 144994, above 858899. -/
theorem row_144994 : ordinaryPi (FullData.A.row (144994 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 858899) := ⟨Elkies28.K28Z020.datum675.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144994 : Fin 149155) 858899
    Elkies28.K28Z020.datum675.translatedRoot Elkies28.K28Z020.datum676.translatedRoot Elkies28.K28Z020.datum677.translatedRoot
    Elkies28.K28Z020.datum675.exponent Elkies28.K28Z020.datum676.exponent Elkies28.K28Z020.datum677.exponent
    Elkies28.K28Z020.datum675.root Elkies28.K28Z020.datum676.root Elkies28.K28Z020.datum677.root
    68092 68093 68094
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum675 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum675 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum675 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum675 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum675 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68092, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum676 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum676 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum676 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum676 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum676 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68093, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum677 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum677 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum677 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum677 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum677 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68094, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144994) =
      [(68092, 2), (68093, 2), (68094, 2)])

/-- Fully split scalar CSR row 144995, above 858943. -/
theorem row_144995 : ordinaryPi (FullData.A.row (144995 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 858943) := ⟨Elkies28.K28Z020.datum680.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144995 : Fin 149155) 858943
    Elkies28.K28Z020.datum680.translatedRoot Elkies28.K28Z020.datum681.translatedRoot Elkies28.K28Z020.datum682.translatedRoot
    Elkies28.K28Z020.datum680.exponent Elkies28.K28Z020.datum681.exponent Elkies28.K28Z020.datum682.exponent
    Elkies28.K28Z020.datum680.root Elkies28.K28Z020.datum681.root Elkies28.K28Z020.datum682.root
    68097 68098 68099
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum680 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum680 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum680 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum680 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum680 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68097, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum681 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum681 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum681 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum681 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum681 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68098, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum682 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum682 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum682 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum682 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum682 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68099, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144995) =
      [(68097, 2), (68098, 2), (68099, 2)])

/-- Fully split scalar CSR row 144996, above 859031. -/
theorem row_144996 : ordinaryPi (FullData.A.row (144996 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 859031) := ⟨Elkies28.K28Z020.datum686.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144996 : Fin 149155) 859031
    Elkies28.K28Z020.datum686.translatedRoot Elkies28.K28Z020.datum687.translatedRoot Elkies28.K28Z020.datum688.translatedRoot
    Elkies28.K28Z020.datum686.exponent Elkies28.K28Z020.datum687.exponent Elkies28.K28Z020.datum688.exponent
    Elkies28.K28Z020.datum686.root Elkies28.K28Z020.datum687.root Elkies28.K28Z020.datum688.root
    68103 68104 68105
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum686 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum686 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum686 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum686 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum686 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68103, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum687 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum687 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum687 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum687 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum687 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68104, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum688 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum688 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum688 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum688 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum688 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68105, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144996) =
      [(68103, 2), (68104, 2), (68105, 2)])

/-- Fully split scalar CSR row 144997, above 859049. -/
theorem row_144997 : ordinaryPi (FullData.A.row (144997 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 859049) := ⟨Elkies28.K28Z020.datum689.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144997 : Fin 149155) 859049
    Elkies28.K28Z020.datum689.translatedRoot Elkies28.K28Z020.datum690.translatedRoot Elkies28.K28Z020.datum691.translatedRoot
    Elkies28.K28Z020.datum689.exponent Elkies28.K28Z020.datum690.exponent Elkies28.K28Z020.datum691.exponent
    Elkies28.K28Z020.datum689.root Elkies28.K28Z020.datum690.root Elkies28.K28Z020.datum691.root
    68106 68107 68108
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum689 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum689 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum689 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum689 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum689 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68106, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum690 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum690 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum690 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum690 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum690 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68107, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum691 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum691 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum691 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum691 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum691 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68108, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144997) =
      [(68106, 2), (68107, 2), (68108, 2)])

/-- Fully split scalar CSR row 144998, above 859051. -/
theorem row_144998 : ordinaryPi (FullData.A.row (144998 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 859051) := ⟨Elkies28.K28Z020.datum692.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144998 : Fin 149155) 859051
    Elkies28.K28Z020.datum692.translatedRoot Elkies28.K28Z020.datum693.translatedRoot Elkies28.K28Z020.datum694.translatedRoot
    Elkies28.K28Z020.datum692.exponent Elkies28.K28Z020.datum693.exponent Elkies28.K28Z020.datum694.exponent
    Elkies28.K28Z020.datum692.root Elkies28.K28Z020.datum693.root Elkies28.K28Z020.datum694.root
    68109 68110 68111
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum692 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum692 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum692 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum692 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum692 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68109, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum693 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum693 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum693 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum693 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum693 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum694 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum694 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum694 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum694 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum694 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68111, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144998) =
      [(68109, 2), (68110, 2), (68111, 2)])

/-- Fully split scalar CSR row 144999, above 859057. -/
theorem row_144999 : ordinaryPi (FullData.A.row (144999 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 859057) := ⟨Elkies28.K28Z020.datum695.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144999 : Fin 149155) 859057
    Elkies28.K28Z020.datum695.translatedRoot Elkies28.K28Z020.datum696.translatedRoot Elkies28.K28Z020.datum697.translatedRoot
    Elkies28.K28Z020.datum695.exponent Elkies28.K28Z020.datum696.exponent Elkies28.K28Z020.datum697.exponent
    Elkies28.K28Z020.datum695.root Elkies28.K28Z020.datum696.root Elkies28.K28Z020.datum697.root
    68112 68113 68114
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum695 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum695 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum695 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum695 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum695 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68112, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum696 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum696 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum696 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum696 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum696 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68113, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum697 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum697 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum697 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum697 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum697 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68114, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144999) =
      [(68112, 2), (68113, 2), (68114, 2)])

/-- Fully split scalar CSR row 145000, above 859109. -/
theorem row_145000 : ordinaryPi (FullData.A.row (145000 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 859109) := ⟨Elkies28.K28Z020.datum700.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145000 : Fin 149155) 859109
    Elkies28.K28Z020.datum700.translatedRoot Elkies28.K28Z020.datum701.translatedRoot Elkies28.K28Z020.datum702.translatedRoot
    Elkies28.K28Z020.datum700.exponent Elkies28.K28Z020.datum701.exponent Elkies28.K28Z020.datum702.exponent
    Elkies28.K28Z020.datum700.root Elkies28.K28Z020.datum701.root Elkies28.K28Z020.datum702.root
    68117 68118 68119
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum700 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum700 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum700 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum700 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum700 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68117, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum701 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum701 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum701 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum701 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum701 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68118, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum702 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum702 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum702 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum702 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum702 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68119, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145000) =
      [(68117, 2), (68118, 2), (68119, 2)])

/-- Fully split scalar CSR row 145001, above 859213. -/
theorem row_145001 : ordinaryPi (FullData.A.row (145001 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 859213) := ⟨Elkies28.K28Z020.datum705.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145001 : Fin 149155) 859213
    Elkies28.K28Z020.datum705.translatedRoot Elkies28.K28Z020.datum706.translatedRoot Elkies28.K28Z020.datum707.translatedRoot
    Elkies28.K28Z020.datum705.exponent Elkies28.K28Z020.datum706.exponent Elkies28.K28Z020.datum707.exponent
    Elkies28.K28Z020.datum705.root Elkies28.K28Z020.datum706.root Elkies28.K28Z020.datum707.root
    68122 68123 68124
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum705 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum705 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum705 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum705 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum705 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68122, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum706 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum706 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum706 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum706 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum706 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68123, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum707 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum707 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum707 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum707 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum707 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68124, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145001) =
      [(68122, 2), (68123, 2), (68124, 2)])

/-- Fully split scalar CSR row 145002, above 859223. -/
theorem row_145002 : ordinaryPi (FullData.A.row (145002 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 859223) := ⟨Elkies28.K28Z020.datum708.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145002 : Fin 149155) 859223
    Elkies28.K28Z020.datum708.translatedRoot Elkies28.K28Z020.datum709.translatedRoot Elkies28.K28Z020.datum710.translatedRoot
    Elkies28.K28Z020.datum708.exponent Elkies28.K28Z020.datum709.exponent Elkies28.K28Z020.datum710.exponent
    Elkies28.K28Z020.datum708.root Elkies28.K28Z020.datum709.root Elkies28.K28Z020.datum710.root
    68125 68126 68127
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum708 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum708 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum708 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum708 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum708 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68125, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum709 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum709 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum709 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum709 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum709 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68126, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum710 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum710 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum710 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum710 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum710 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68127, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145002) =
      [(68125, 2), (68126, 2), (68127, 2)])

/-- Fully split scalar CSR row 145003, above 859493. -/
theorem row_145003 : ordinaryPi (FullData.A.row (145003 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 859493) := ⟨Elkies28.K28Z020.datum725.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145003 : Fin 149155) 859493
    Elkies28.K28Z020.datum725.translatedRoot Elkies28.K28Z020.datum726.translatedRoot Elkies28.K28Z020.datum727.translatedRoot
    Elkies28.K28Z020.datum725.exponent Elkies28.K28Z020.datum726.exponent Elkies28.K28Z020.datum727.exponent
    Elkies28.K28Z020.datum725.root Elkies28.K28Z020.datum726.root Elkies28.K28Z020.datum727.root
    68142 68143 68144
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum725 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum725 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum725 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum725 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum725 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68142, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum726 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum726 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum726 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum726 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum726 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68143, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum727 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum727 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum727 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum727 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum727 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68144, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145003) =
      [(68142, 2), (68143, 2), (68144, 2)])

/-- Fully split scalar CSR row 145004, above 859553. -/
theorem row_145004 : ordinaryPi (FullData.A.row (145004 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 859553) := ⟨Elkies28.K28Z020.datum729.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145004 : Fin 149155) 859553
    Elkies28.K28Z020.datum729.translatedRoot Elkies28.K28Z020.datum730.translatedRoot Elkies28.K28Z020.datum731.translatedRoot
    Elkies28.K28Z020.datum729.exponent Elkies28.K28Z020.datum730.exponent Elkies28.K28Z020.datum731.exponent
    Elkies28.K28Z020.datum729.root Elkies28.K28Z020.datum730.root Elkies28.K28Z020.datum731.root
    68146 68147 68148
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum729 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum729 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum729 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum729 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum729 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68146, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum730 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum730 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum730 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum730 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum730 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68147, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum731 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum731 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum731 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum731 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum731 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68148, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145004) =
      [(68146, 2), (68147, 2), (68148, 2)])

/-- Fully split scalar CSR row 145005, above 859561. -/
theorem row_145005 : ordinaryPi (FullData.A.row (145005 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 859561) := ⟨Elkies28.K28Z020.datum733.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145005 : Fin 149155) 859561
    Elkies28.K28Z020.datum733.translatedRoot Elkies28.K28Z020.datum734.translatedRoot Elkies28.K28Z020.datum735.translatedRoot
    Elkies28.K28Z020.datum733.exponent Elkies28.K28Z020.datum734.exponent Elkies28.K28Z020.datum735.exponent
    Elkies28.K28Z020.datum733.root Elkies28.K28Z020.datum734.root Elkies28.K28Z020.datum735.root
    68150 68151 68152
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum733 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum733 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum733 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum733 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum733 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68150, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum734 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum734 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum734 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum734 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum734 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68151, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum735 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum735 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum735 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum735 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum735 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68152, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145005) =
      [(68150, 2), (68151, 2), (68152, 2)])

/-- Fully split scalar CSR row 145006, above 859669. -/
theorem row_145006 : ordinaryPi (FullData.A.row (145006 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 859669) := ⟨Elkies28.K28Z020.datum740.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145006 : Fin 149155) 859669
    Elkies28.K28Z020.datum740.translatedRoot Elkies28.K28Z020.datum741.translatedRoot Elkies28.K28Z020.datum742.translatedRoot
    Elkies28.K28Z020.datum740.exponent Elkies28.K28Z020.datum741.exponent Elkies28.K28Z020.datum742.exponent
    Elkies28.K28Z020.datum740.root Elkies28.K28Z020.datum741.root Elkies28.K28Z020.datum742.root
    68157 68158 68159
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum740 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum740 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum740 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum740 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum740 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68157, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum741 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum741 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum741 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum741 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum741 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68158, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum742 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum742 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum742 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum742 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum742 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68159, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145006) =
      [(68157, 2), (68158, 2), (68159, 2)])

/-- Fully split scalar CSR row 145007, above 860077. -/
theorem row_145007 : ordinaryPi (FullData.A.row (145007 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 860077) := ⟨Elkies28.K28Z020.datum758.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145007 : Fin 149155) 860077
    Elkies28.K28Z020.datum758.translatedRoot Elkies28.K28Z020.datum759.translatedRoot Elkies28.K28Z020.datum760.translatedRoot
    Elkies28.K28Z020.datum758.exponent Elkies28.K28Z020.datum759.exponent Elkies28.K28Z020.datum760.exponent
    Elkies28.K28Z020.datum758.root Elkies28.K28Z020.datum759.root Elkies28.K28Z020.datum760.root
    68175 68176 68177
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum758 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum758 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum758 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum758 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum758 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68175, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum759 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum759 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum759 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum759 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum759 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68176, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum760 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum760 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum760 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum760 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum760 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68177, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145007) =
      [(68175, 2), (68176, 2), (68177, 2)])

/-- Fully split scalar CSR row 145008, above 860357. -/
theorem row_145008 : ordinaryPi (FullData.A.row (145008 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 860357) := ⟨Elkies28.K28Z020.datum768.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145008 : Fin 149155) 860357
    Elkies28.K28Z020.datum768.translatedRoot Elkies28.K28Z020.datum769.translatedRoot Elkies28.K28Z020.datum770.translatedRoot
    Elkies28.K28Z020.datum768.exponent Elkies28.K28Z020.datum769.exponent Elkies28.K28Z020.datum770.exponent
    Elkies28.K28Z020.datum768.root Elkies28.K28Z020.datum769.root Elkies28.K28Z020.datum770.root
    68185 68186 68187
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum768 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum768 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum768 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum768 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum768 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68185, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum769 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum769 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum769 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum769 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum769 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68186, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum770 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum770 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum770 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum770 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum770 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68187, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145008) =
      [(68185, 2), (68186, 2), (68187, 2)])

/-- Fully split scalar CSR row 145009, above 860441. -/
theorem row_145009 : ordinaryPi (FullData.A.row (145009 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 860441) := ⟨Elkies28.K28Z020.datum777.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145009 : Fin 149155) 860441
    Elkies28.K28Z020.datum777.translatedRoot Elkies28.K28Z020.datum778.translatedRoot Elkies28.K28Z020.datum779.translatedRoot
    Elkies28.K28Z020.datum777.exponent Elkies28.K28Z020.datum778.exponent Elkies28.K28Z020.datum779.exponent
    Elkies28.K28Z020.datum777.root Elkies28.K28Z020.datum778.root Elkies28.K28Z020.datum779.root
    68194 68195 68196
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum777 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum777 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum777 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum777 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum777 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68194, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum778 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum778 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum778 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum778 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum778 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68195, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum779 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum779 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum779 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum779 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum779 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68196, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145009) =
      [(68194, 2), (68195, 2), (68196, 2)])

/-- Fully split scalar CSR row 145010, above 860479. -/
theorem row_145010 : ordinaryPi (FullData.A.row (145010 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 860479) := ⟨Elkies28.K28Z020.datum780.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145010 : Fin 149155) 860479
    Elkies28.K28Z020.datum780.translatedRoot Elkies28.K28Z020.datum781.translatedRoot Elkies28.K28Z020.datum782.translatedRoot
    Elkies28.K28Z020.datum780.exponent Elkies28.K28Z020.datum781.exponent Elkies28.K28Z020.datum782.exponent
    Elkies28.K28Z020.datum780.root Elkies28.K28Z020.datum781.root Elkies28.K28Z020.datum782.root
    68197 68198 68199
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum780 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum780 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum780 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum780 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum780 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68197, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum781 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum781 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum781 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum781 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum781 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68198, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum782 ∈ Elkies28.K28C340.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum782 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum782 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum782 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum782 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68199, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145010) =
      [(68197, 2), (68198, 2), (68199, 2)])

/-- Fully split scalar CSR row 145011, above 860543. -/
theorem row_145011 : ordinaryPi (FullData.A.row (145011 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 860543) := ⟨Elkies28.K28Z020.datum786.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145011 : Fin 149155) 860543
    Elkies28.K28Z020.datum786.translatedRoot Elkies28.K28Z020.datum787.translatedRoot Elkies28.K28Z020.datum788.translatedRoot
    Elkies28.K28Z020.datum786.exponent Elkies28.K28Z020.datum787.exponent Elkies28.K28Z020.datum788.exponent
    Elkies28.K28Z020.datum786.root Elkies28.K28Z020.datum787.root Elkies28.K28Z020.datum788.root
    68203 68204 68205
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum786 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum786 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum786 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum786 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum786 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68203, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum787 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum787 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum787 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum787 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum787 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68204, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum788 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum788 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum788 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum788 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum788 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68205, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145011) =
      [(68203, 2), (68204, 2), (68205, 2)])

/-- Fully split scalar CSR row 145012, above 860569. -/
theorem row_145012 : ordinaryPi (FullData.A.row (145012 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 860569) := ⟨Elkies28.K28Z020.datum789.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145012 : Fin 149155) 860569
    Elkies28.K28Z020.datum789.translatedRoot Elkies28.K28Z020.datum790.translatedRoot Elkies28.K28Z020.datum791.translatedRoot
    Elkies28.K28Z020.datum789.exponent Elkies28.K28Z020.datum790.exponent Elkies28.K28Z020.datum791.exponent
    Elkies28.K28Z020.datum789.root Elkies28.K28Z020.datum790.root Elkies28.K28Z020.datum791.root
    68206 68207 68208
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum789 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum789 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum789 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum789 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum789 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68206, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum790 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum790 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum790 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum790 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum790 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68207, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum791 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum791 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum791 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum791 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum791 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68208, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145012) =
      [(68206, 2), (68207, 2), (68208, 2)])

/-- Fully split scalar CSR row 145013, above 860579. -/
theorem row_145013 : ordinaryPi (FullData.A.row (145013 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 860579) := ⟨Elkies28.K28Z020.datum792.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145013 : Fin 149155) 860579
    Elkies28.K28Z020.datum792.translatedRoot Elkies28.K28Z020.datum793.translatedRoot Elkies28.K28Z020.datum794.translatedRoot
    Elkies28.K28Z020.datum792.exponent Elkies28.K28Z020.datum793.exponent Elkies28.K28Z020.datum794.exponent
    Elkies28.K28Z020.datum792.root Elkies28.K28Z020.datum793.root Elkies28.K28Z020.datum794.root
    68209 68210 68211
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum792 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum792 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum792 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum792 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum792 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68209, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum793 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum793 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum793 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum793 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum793 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68210, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum794 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum794 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum794 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum794 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum794 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68211, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145013) =
      [(68209, 2), (68210, 2), (68211, 2)])

/-- Fully split scalar CSR row 145014, above 860593. -/
theorem row_145014 : ordinaryPi (FullData.A.row (145014 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 860593) := ⟨Elkies28.K28Z020.datum796.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145014 : Fin 149155) 860593
    Elkies28.K28Z020.datum796.translatedRoot Elkies28.K28Z020.datum797.translatedRoot Elkies28.K28Z020.datum798.translatedRoot
    Elkies28.K28Z020.datum796.exponent Elkies28.K28Z020.datum797.exponent Elkies28.K28Z020.datum798.exponent
    Elkies28.K28Z020.datum796.root Elkies28.K28Z020.datum797.root Elkies28.K28Z020.datum798.root
    68213 68214 68215
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum796 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum796 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum796 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum796 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum796 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68213, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum797 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum797 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum797 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum797 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum797 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum798 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum798 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum798 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum798 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum798 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68215, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145014) =
      [(68213, 2), (68214, 2), (68215, 2)])

/-- Fully split scalar CSR row 145015, above 860599. -/
theorem row_145015 : ordinaryPi (FullData.A.row (145015 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 860599) := ⟨Elkies28.K28Z020.datum799.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145015 : Fin 149155) 860599
    Elkies28.K28Z020.datum799.translatedRoot Elkies28.K28Z020.datum800.translatedRoot Elkies28.K28Z020.datum801.translatedRoot
    Elkies28.K28Z020.datum799.exponent Elkies28.K28Z020.datum800.exponent Elkies28.K28Z020.datum801.exponent
    Elkies28.K28Z020.datum799.root Elkies28.K28Z020.datum800.root Elkies28.K28Z020.datum801.root
    68216 68217 68218
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum799 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum799 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum799 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum799 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum799 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68216, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum800 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum800 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum800 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum800 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum800 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum801 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum801 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum801 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum801 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum801 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68218, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145015) =
      [(68216, 2), (68217, 2), (68218, 2)])

/-- Fully split scalar CSR row 145016, above 860689. -/
theorem row_145016 : ordinaryPi (FullData.A.row (145016 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 860689) := ⟨Elkies28.K28Z020.datum805.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145016 : Fin 149155) 860689
    Elkies28.K28Z020.datum805.translatedRoot Elkies28.K28Z020.datum806.translatedRoot Elkies28.K28Z020.datum807.translatedRoot
    Elkies28.K28Z020.datum805.exponent Elkies28.K28Z020.datum806.exponent Elkies28.K28Z020.datum807.exponent
    Elkies28.K28Z020.datum805.root Elkies28.K28Z020.datum806.root Elkies28.K28Z020.datum807.root
    68222 68223 68224
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum805 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum805 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum805 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum805 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum805 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68222, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum806 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum806 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum806 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum806 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum806 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68223, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum807 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum807 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum807 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum807 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum807 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68224, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145016) =
      [(68222, 2), (68223, 2), (68224, 2)])

/-- Fully split scalar CSR row 145017, above 860887. -/
theorem row_145017 : ordinaryPi (FullData.A.row (145017 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 860887) := ⟨Elkies28.K28Z020.datum816.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145017 : Fin 149155) 860887
    Elkies28.K28Z020.datum816.translatedRoot Elkies28.K28Z020.datum817.translatedRoot Elkies28.K28Z020.datum818.translatedRoot
    Elkies28.K28Z020.datum816.exponent Elkies28.K28Z020.datum817.exponent Elkies28.K28Z020.datum818.exponent
    Elkies28.K28Z020.datum816.root Elkies28.K28Z020.datum817.root Elkies28.K28Z020.datum818.root
    68233 68234 68235
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum816 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum816 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum816 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum816 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum816 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68233, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum817 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum817 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum817 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum817 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum817 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68234, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum818 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum818 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum818 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum818 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum818 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68235, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145017) =
      [(68233, 2), (68234, 2), (68235, 2)])

/-- Fully split scalar CSR row 145018, above 860911. -/
theorem row_145018 : ordinaryPi (FullData.A.row (145018 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 860911) := ⟨Elkies28.K28Z020.datum820.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145018 : Fin 149155) 860911
    Elkies28.K28Z020.datum820.translatedRoot Elkies28.K28Z020.datum821.translatedRoot Elkies28.K28Z020.datum822.translatedRoot
    Elkies28.K28Z020.datum820.exponent Elkies28.K28Z020.datum821.exponent Elkies28.K28Z020.datum822.exponent
    Elkies28.K28Z020.datum820.root Elkies28.K28Z020.datum821.root Elkies28.K28Z020.datum822.root
    68237 68238 68239
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum820 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum820 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum820 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum820 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum820 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68237, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum821 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum821 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum821 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum821 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum821 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68238, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum822 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum822 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum822 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum822 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum822 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68239, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145018) =
      [(68237, 2), (68238, 2), (68239, 2)])

/-- Fully split scalar CSR row 145019, above 860929. -/
theorem row_145019 : ordinaryPi (FullData.A.row (145019 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 860929) := ⟨Elkies28.K28Z020.datum823.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145019 : Fin 149155) 860929
    Elkies28.K28Z020.datum823.translatedRoot Elkies28.K28Z020.datum824.translatedRoot Elkies28.K28Z020.datum825.translatedRoot
    Elkies28.K28Z020.datum823.exponent Elkies28.K28Z020.datum824.exponent Elkies28.K28Z020.datum825.exponent
    Elkies28.K28Z020.datum823.root Elkies28.K28Z020.datum824.root Elkies28.K28Z020.datum825.root
    68240 68241 68242
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum823 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum823 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum823 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum823 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum823 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68240, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum824 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum824 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum824 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum824 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum824 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68241, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum825 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum825 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum825 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum825 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum825 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68242, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145019) =
      [(68240, 2), (68241, 2), (68242, 2)])

/-- Fully split scalar CSR row 145020, above 861031. -/
theorem row_145020 : ordinaryPi (FullData.A.row (145020 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 861031) := ⟨Elkies28.K28Z020.datum832.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145020 : Fin 149155) 861031
    Elkies28.K28Z020.datum832.translatedRoot Elkies28.K28Z020.datum833.translatedRoot Elkies28.K28Z020.datum834.translatedRoot
    Elkies28.K28Z020.datum832.exponent Elkies28.K28Z020.datum833.exponent Elkies28.K28Z020.datum834.exponent
    Elkies28.K28Z020.datum832.root Elkies28.K28Z020.datum833.root Elkies28.K28Z020.datum834.root
    68249 68250 68251
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum832 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum832 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum832 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum832 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum832 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68249, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum833 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum833 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum833 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum833 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum833 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68250, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum834 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum834 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum834 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum834 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum834 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68251, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145020) =
      [(68249, 2), (68250, 2), (68251, 2)])

/-- Fully split scalar CSR row 145021, above 861043. -/
theorem row_145021 : ordinaryPi (FullData.A.row (145021 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 861043) := ⟨Elkies28.K28Z020.datum835.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145021 : Fin 149155) 861043
    Elkies28.K28Z020.datum835.translatedRoot Elkies28.K28Z020.datum836.translatedRoot Elkies28.K28Z020.datum837.translatedRoot
    Elkies28.K28Z020.datum835.exponent Elkies28.K28Z020.datum836.exponent Elkies28.K28Z020.datum837.exponent
    Elkies28.K28Z020.datum835.root Elkies28.K28Z020.datum836.root Elkies28.K28Z020.datum837.root
    68252 68253 68254
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum835 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum835 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum835 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum835 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum835 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68252, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum836 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum836 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum836 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum836 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum836 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68253, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum837 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum837 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum837 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum837 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum837 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68254, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145021) =
      [(68252, 2), (68253, 2), (68254, 2)])

/-- Fully split scalar CSR row 145022, above 861079. -/
theorem row_145022 : ordinaryPi (FullData.A.row (145022 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 861079) := ⟨Elkies28.K28Z020.datum840.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145022 : Fin 149155) 861079
    Elkies28.K28Z020.datum840.translatedRoot Elkies28.K28Z020.datum841.translatedRoot Elkies28.K28Z020.datum842.translatedRoot
    Elkies28.K28Z020.datum840.exponent Elkies28.K28Z020.datum841.exponent Elkies28.K28Z020.datum842.exponent
    Elkies28.K28Z020.datum840.root Elkies28.K28Z020.datum841.root Elkies28.K28Z020.datum842.root
    68257 68258 68259
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum840 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum840 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum840 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum840 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum840 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68257, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum841 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum841 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum841 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum841 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum841 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68258, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum842 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum842 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum842 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum842 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum842 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68259, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145022) =
      [(68257, 2), (68258, 2), (68259, 2)])

/-- Fully split scalar CSR row 145023, above 861083. -/
theorem row_145023 : ordinaryPi (FullData.A.row (145023 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 861083) := ⟨Elkies28.K28Z020.datum843.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145023 : Fin 149155) 861083
    Elkies28.K28Z020.datum843.translatedRoot Elkies28.K28Z020.datum844.translatedRoot Elkies28.K28Z020.datum845.translatedRoot
    Elkies28.K28Z020.datum843.exponent Elkies28.K28Z020.datum844.exponent Elkies28.K28Z020.datum845.exponent
    Elkies28.K28Z020.datum843.root Elkies28.K28Z020.datum844.root Elkies28.K28Z020.datum845.root
    68260 68261 68262
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum843 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum843 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum843 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum843 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum843 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68260, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum844 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum844 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum844 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum844 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum844 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68261, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum845 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum845 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum845 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum845 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum845 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68262, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145023) =
      [(68260, 2), (68261, 2), (68262, 2)])

/-- Fully split scalar CSR row 145024, above 861121. -/
theorem row_145024 : ordinaryPi (FullData.A.row (145024 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 861121) := ⟨Elkies28.K28Z020.datum847.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145024 : Fin 149155) 861121
    Elkies28.K28Z020.datum847.translatedRoot Elkies28.K28Z020.datum848.translatedRoot Elkies28.K28Z020.datum849.translatedRoot
    Elkies28.K28Z020.datum847.exponent Elkies28.K28Z020.datum848.exponent Elkies28.K28Z020.datum849.exponent
    Elkies28.K28Z020.datum847.root Elkies28.K28Z020.datum848.root Elkies28.K28Z020.datum849.root
    68264 68265 68266
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum847 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum847 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum847 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum847 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum847 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68264, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum848 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum848 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum848 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum848 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum848 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68265, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum849 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum849 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum849 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum849 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum849 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68266, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145024) =
      [(68264, 2), (68265, 2), (68266, 2)])

/-- Fully split scalar CSR row 145025, above 861293. -/
theorem row_145025 : ordinaryPi (FullData.A.row (145025 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 861293) := ⟨Elkies28.K28Z020.datum856.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145025 : Fin 149155) 861293
    Elkies28.K28Z020.datum856.translatedRoot Elkies28.K28Z020.datum857.translatedRoot Elkies28.K28Z020.datum858.translatedRoot
    Elkies28.K28Z020.datum856.exponent Elkies28.K28Z020.datum857.exponent Elkies28.K28Z020.datum858.exponent
    Elkies28.K28Z020.datum856.root Elkies28.K28Z020.datum857.root Elkies28.K28Z020.datum858.root
    68273 68274 68275
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum856 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum856 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum856 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum856 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum856 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68273, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum857 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum857 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum857 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum857 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum857 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68274, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum858 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum858 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum858 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum858 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum858 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68275, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145025) =
      [(68273, 2), (68274, 2), (68275, 2)])

/-- Fully split scalar CSR row 145026, above 861317. -/
theorem row_145026 : ordinaryPi (FullData.A.row (145026 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 861317) := ⟨Elkies28.K28Z020.datum860.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145026 : Fin 149155) 861317
    Elkies28.K28Z020.datum860.translatedRoot Elkies28.K28Z020.datum861.translatedRoot Elkies28.K28Z020.datum862.translatedRoot
    Elkies28.K28Z020.datum860.exponent Elkies28.K28Z020.datum861.exponent Elkies28.K28Z020.datum862.exponent
    Elkies28.K28Z020.datum860.root Elkies28.K28Z020.datum861.root Elkies28.K28Z020.datum862.root
    68277 68278 68279
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum860 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum860 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum860 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum860 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum860 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68277, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum861 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum861 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum861 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum861 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum861 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68278, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum862 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum862 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum862 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum862 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum862 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68279, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145026) =
      [(68277, 2), (68278, 2), (68279, 2)])

/-- Fully split scalar CSR row 145027, above 861547. -/
theorem row_145027 : ordinaryPi (FullData.A.row (145027 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 861547) := ⟨Elkies28.K28Z020.datum871.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145027 : Fin 149155) 861547
    Elkies28.K28Z020.datum871.translatedRoot Elkies28.K28Z020.datum872.translatedRoot Elkies28.K28Z020.datum873.translatedRoot
    Elkies28.K28Z020.datum871.exponent Elkies28.K28Z020.datum872.exponent Elkies28.K28Z020.datum873.exponent
    Elkies28.K28Z020.datum871.root Elkies28.K28Z020.datum872.root Elkies28.K28Z020.datum873.root
    68288 68289 68290
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum871 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum871 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum871 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum871 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum871 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68288, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum872 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum872 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum872 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum872 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum872 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68289, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum873 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum873 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum873 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum873 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum873 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68290, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145027) =
      [(68288, 2), (68289, 2), (68290, 2)])

/-- Fully split scalar CSR row 145028, above 861739. -/
theorem row_145028 : ordinaryPi (FullData.A.row (145028 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 861739) := ⟨Elkies28.K28Z020.datum883.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145028 : Fin 149155) 861739
    Elkies28.K28Z020.datum883.translatedRoot Elkies28.K28Z020.datum884.translatedRoot Elkies28.K28Z020.datum885.translatedRoot
    Elkies28.K28Z020.datum883.exponent Elkies28.K28Z020.datum884.exponent Elkies28.K28Z020.datum885.exponent
    Elkies28.K28Z020.datum883.root Elkies28.K28Z020.datum884.root Elkies28.K28Z020.datum885.root
    68300 68301 68302
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum883 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum883 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum883 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum883 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum883 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68300, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum884 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum884 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum884 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum884 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum884 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68301, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum885 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum885 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum885 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum885 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum885 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68302, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145028) =
      [(68300, 2), (68301, 2), (68302, 2)])

/-- Fully split scalar CSR row 145029, above 861901. -/
theorem row_145029 : ordinaryPi (FullData.A.row (145029 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 861901) := ⟨Elkies28.K28Z020.datum895.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145029 : Fin 149155) 861901
    Elkies28.K28Z020.datum895.translatedRoot Elkies28.K28Z020.datum896.translatedRoot Elkies28.K28Z020.datum897.translatedRoot
    Elkies28.K28Z020.datum895.exponent Elkies28.K28Z020.datum896.exponent Elkies28.K28Z020.datum897.exponent
    Elkies28.K28Z020.datum895.root Elkies28.K28Z020.datum896.root Elkies28.K28Z020.datum897.root
    68312 68313 68314
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum895 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum895 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum895 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum895 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum895 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68312, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum896 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum896 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum896 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum896 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum896 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68313, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum897 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum897 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum897 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum897 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum897 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68314, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145029) =
      [(68312, 2), (68313, 2), (68314, 2)])

/-- Fully split scalar CSR row 145030, above 861941. -/
theorem row_145030 : ordinaryPi (FullData.A.row (145030 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 861941) := ⟨Elkies28.K28Z020.datum901.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145030 : Fin 149155) 861941
    Elkies28.K28Z020.datum901.translatedRoot Elkies28.K28Z020.datum902.translatedRoot Elkies28.K28Z020.datum903.translatedRoot
    Elkies28.K28Z020.datum901.exponent Elkies28.K28Z020.datum902.exponent Elkies28.K28Z020.datum903.exponent
    Elkies28.K28Z020.datum901.root Elkies28.K28Z020.datum902.root Elkies28.K28Z020.datum903.root
    68318 68319 68320
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum901 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum901 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum901 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum901 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum901 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68318, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum902 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum902 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum902 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum902 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum902 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68319, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum903 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum903 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum903 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum903 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum903 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68320, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145030) =
      [(68318, 2), (68319, 2), (68320, 2)])

/-- Fully split scalar CSR row 145031, above 862013. -/
theorem row_145031 : ordinaryPi (FullData.A.row (145031 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 862013) := ⟨Elkies28.K28Z020.datum909.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145031 : Fin 149155) 862013
    Elkies28.K28Z020.datum909.translatedRoot Elkies28.K28Z020.datum910.translatedRoot Elkies28.K28Z020.datum911.translatedRoot
    Elkies28.K28Z020.datum909.exponent Elkies28.K28Z020.datum910.exponent Elkies28.K28Z020.datum911.exponent
    Elkies28.K28Z020.datum909.root Elkies28.K28Z020.datum910.root Elkies28.K28Z020.datum911.root
    68326 68327 68328
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum909 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum909 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum909 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum909 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum909 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68326, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum910 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum910 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum910 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum910 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum910 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68327, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum911 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum911 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum911 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum911 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum911 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68328, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145031) =
      [(68326, 2), (68327, 2), (68328, 2)])

/-- Fully split scalar CSR row 145032, above 862123. -/
theorem row_145032 : ordinaryPi (FullData.A.row (145032 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 862123) := ⟨Elkies28.K28Z020.datum915.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145032 : Fin 149155) 862123
    Elkies28.K28Z020.datum915.translatedRoot Elkies28.K28Z020.datum916.translatedRoot Elkies28.K28Z020.datum917.translatedRoot
    Elkies28.K28Z020.datum915.exponent Elkies28.K28Z020.datum916.exponent Elkies28.K28Z020.datum917.exponent
    Elkies28.K28Z020.datum915.root Elkies28.K28Z020.datum916.root Elkies28.K28Z020.datum917.root
    68332 68333 68334
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum915 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum915 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum915 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum915 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum915 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68332, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum916 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum916 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum916 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum916 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum916 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68333, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum917 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum917 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum917 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum917 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum917 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68334, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145032) =
      [(68332, 2), (68333, 2), (68334, 2)])

/-- Fully split scalar CSR row 145033, above 862129. -/
theorem row_145033 : ordinaryPi (FullData.A.row (145033 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 862129) := ⟨Elkies28.K28Z020.datum918.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145033 : Fin 149155) 862129
    Elkies28.K28Z020.datum918.translatedRoot Elkies28.K28Z020.datum919.translatedRoot Elkies28.K28Z020.datum920.translatedRoot
    Elkies28.K28Z020.datum918.exponent Elkies28.K28Z020.datum919.exponent Elkies28.K28Z020.datum920.exponent
    Elkies28.K28Z020.datum918.root Elkies28.K28Z020.datum919.root Elkies28.K28Z020.datum920.root
    68335 68336 68337
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum918 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum918 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum918 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum918 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum918 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68335, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum919 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum919 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum919 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum919 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum919 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68336, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum920 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum920 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum920 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum920 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum920 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68337, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145033) =
      [(68335, 2), (68336, 2), (68337, 2)])

/-- Fully split scalar CSR row 145034, above 862181. -/
theorem row_145034 : ordinaryPi (FullData.A.row (145034 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 862181) := ⟨Elkies28.K28Z020.datum923.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145034 : Fin 149155) 862181
    Elkies28.K28Z020.datum923.translatedRoot Elkies28.K28Z020.datum924.translatedRoot Elkies28.K28Z020.datum925.translatedRoot
    Elkies28.K28Z020.datum923.exponent Elkies28.K28Z020.datum924.exponent Elkies28.K28Z020.datum925.exponent
    Elkies28.K28Z020.datum923.root Elkies28.K28Z020.datum924.root Elkies28.K28Z020.datum925.root
    68340 68341 68342
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum923 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum923 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum923 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum923 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum923 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68340, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum924 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum924 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum924 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum924 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum924 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68341, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum925 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum925 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum925 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum925 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum925 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68342, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145034) =
      [(68340, 2), (68341, 2), (68342, 2)])

/-- Fully split scalar CSR row 145035, above 862319. -/
theorem row_145035 : ordinaryPi (FullData.A.row (145035 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 862319) := ⟨Elkies28.K28Z020.datum933.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145035 : Fin 149155) 862319
    Elkies28.K28Z020.datum933.translatedRoot Elkies28.K28Z020.datum934.translatedRoot Elkies28.K28Z020.datum935.translatedRoot
    Elkies28.K28Z020.datum933.exponent Elkies28.K28Z020.datum934.exponent Elkies28.K28Z020.datum935.exponent
    Elkies28.K28Z020.datum933.root Elkies28.K28Z020.datum934.root Elkies28.K28Z020.datum935.root
    68350 68351 68352
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum933 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum933 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum933 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum933 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum933 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68350, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum934 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum934 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum934 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum934 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum934 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68351, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum935 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum935 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum935 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum935 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum935 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68352, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145035) =
      [(68350, 2), (68351, 2), (68352, 2)])

/-- Fully split scalar CSR row 145036, above 862331. -/
theorem row_145036 : ordinaryPi (FullData.A.row (145036 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 862331) := ⟨Elkies28.K28Z020.datum936.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145036 : Fin 149155) 862331
    Elkies28.K28Z020.datum936.translatedRoot Elkies28.K28Z020.datum937.translatedRoot Elkies28.K28Z020.datum938.translatedRoot
    Elkies28.K28Z020.datum936.exponent Elkies28.K28Z020.datum937.exponent Elkies28.K28Z020.datum938.exponent
    Elkies28.K28Z020.datum936.root Elkies28.K28Z020.datum937.root Elkies28.K28Z020.datum938.root
    68353 68354 68355
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum936 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum936 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum936 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum936 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum936 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68353, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum937 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum937 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum937 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum937 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum937 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68354, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum938 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum938 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum938 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum938 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum938 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68355, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145036) =
      [(68353, 2), (68354, 2), (68355, 2)])

/-- Fully split scalar CSR row 145037, above 862423. -/
theorem row_145037 : ordinaryPi (FullData.A.row (145037 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 862423) := ⟨Elkies28.K28Z020.datum943.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145037 : Fin 149155) 862423
    Elkies28.K28Z020.datum943.translatedRoot Elkies28.K28Z020.datum944.translatedRoot Elkies28.K28Z020.datum945.translatedRoot
    Elkies28.K28Z020.datum943.exponent Elkies28.K28Z020.datum944.exponent Elkies28.K28Z020.datum945.exponent
    Elkies28.K28Z020.datum943.root Elkies28.K28Z020.datum944.root Elkies28.K28Z020.datum945.root
    68360 68361 68362
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum943 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum943 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum943 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum943 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum943 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68360, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum944 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum944 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum944 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum944 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum944 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68361, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum945 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum945 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum945 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum945 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum945 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68362, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145037) =
      [(68360, 2), (68361, 2), (68362, 2)])

/-- Fully split scalar CSR row 145038, above 862633. -/
theorem row_145038 : ordinaryPi (FullData.A.row (145038 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 862633) := ⟨Elkies28.K28Z020.datum957.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145038 : Fin 149155) 862633
    Elkies28.K28Z020.datum957.translatedRoot Elkies28.K28Z020.datum958.translatedRoot Elkies28.K28Z020.datum959.translatedRoot
    Elkies28.K28Z020.datum957.exponent Elkies28.K28Z020.datum958.exponent Elkies28.K28Z020.datum959.exponent
    Elkies28.K28Z020.datum957.root Elkies28.K28Z020.datum958.root Elkies28.K28Z020.datum959.root
    68374 68375 68376
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum957 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum957 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum957 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum957 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum957 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68374, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum958 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum958 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum958 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum958 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum958 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68375, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum959 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum959 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum959 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum959 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum959 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68376, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145038) =
      [(68374, 2), (68375, 2), (68376, 2)])

/-- Fully split scalar CSR row 145039, above 862727. -/
theorem row_145039 : ordinaryPi (FullData.A.row (145039 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 862727) := ⟨Elkies28.K28Z020.datum964.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145039 : Fin 149155) 862727
    Elkies28.K28Z020.datum964.translatedRoot Elkies28.K28Z020.datum965.translatedRoot Elkies28.K28Z020.datum966.translatedRoot
    Elkies28.K28Z020.datum964.exponent Elkies28.K28Z020.datum965.exponent Elkies28.K28Z020.datum966.exponent
    Elkies28.K28Z020.datum964.root Elkies28.K28Z020.datum965.root Elkies28.K28Z020.datum966.root
    68381 68382 68383
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum964 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum964 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum964 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum964 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum964 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68381, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum965 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum965 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum965 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum965 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum965 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68382, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum966 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum966 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum966 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum966 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum966 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68383, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145039) =
      [(68381, 2), (68382, 2), (68383, 2)])

/-- Fully split scalar CSR row 145040, above 862879. -/
theorem row_145040 : ordinaryPi (FullData.A.row (145040 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 862879) := ⟨Elkies28.K28Z020.datum972.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145040 : Fin 149155) 862879
    Elkies28.K28Z020.datum972.translatedRoot Elkies28.K28Z020.datum973.translatedRoot Elkies28.K28Z020.datum974.translatedRoot
    Elkies28.K28Z020.datum972.exponent Elkies28.K28Z020.datum973.exponent Elkies28.K28Z020.datum974.exponent
    Elkies28.K28Z020.datum972.root Elkies28.K28Z020.datum973.root Elkies28.K28Z020.datum974.root
    68389 68390 68391
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum972 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum972 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum972 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum972 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum972 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68389, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum973 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum973 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum973 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum973 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum973 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68390, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum974 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum974 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum974 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum974 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum974 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68391, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145040) =
      [(68389, 2), (68390, 2), (68391, 2)])

/-- Fully split scalar CSR row 145041, above 863003. -/
theorem row_145041 : ordinaryPi (FullData.A.row (145041 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 863003) := ⟨Elkies28.K28Z020.datum981.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145041 : Fin 149155) 863003
    Elkies28.K28Z020.datum981.translatedRoot Elkies28.K28Z020.datum982.translatedRoot Elkies28.K28Z020.datum983.translatedRoot
    Elkies28.K28Z020.datum981.exponent Elkies28.K28Z020.datum982.exponent Elkies28.K28Z020.datum983.exponent
    Elkies28.K28Z020.datum981.root Elkies28.K28Z020.datum982.root Elkies28.K28Z020.datum983.root
    68398 68399 68400
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum981 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum981 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum981 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum981 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum981 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68398, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum982 ∈ Elkies28.K28C341.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum982 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum982 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum982 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum982 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68399, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum983 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum983 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum983 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum983 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum983 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68400, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145041) =
      [(68398, 2), (68399, 2), (68400, 2)])

/-- Fully split scalar CSR row 145042, above 863017. -/
theorem row_145042 : ordinaryPi (FullData.A.row (145042 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 863017) := ⟨Elkies28.K28Z020.datum984.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145042 : Fin 149155) 863017
    Elkies28.K28Z020.datum984.translatedRoot Elkies28.K28Z020.datum985.translatedRoot Elkies28.K28Z020.datum986.translatedRoot
    Elkies28.K28Z020.datum984.exponent Elkies28.K28Z020.datum985.exponent Elkies28.K28Z020.datum986.exponent
    Elkies28.K28Z020.datum984.root Elkies28.K28Z020.datum985.root Elkies28.K28Z020.datum986.root
    68401 68402 68403
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum984 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum984 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum984 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum984 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum984 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68401, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum985 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum985 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum985 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum985 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum985 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68402, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum986 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum986 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum986 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum986 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum986 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68403, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145042) =
      [(68401, 2), (68402, 2), (68403, 2)])

/-- Fully split scalar CSR row 145043, above 863197. -/
theorem row_145043 : ordinaryPi (FullData.A.row (145043 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 863197) := ⟨Elkies28.K28Z020.datum992.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145043 : Fin 149155) 863197
    Elkies28.K28Z020.datum992.translatedRoot Elkies28.K28Z020.datum993.translatedRoot Elkies28.K28Z020.datum994.translatedRoot
    Elkies28.K28Z020.datum992.exponent Elkies28.K28Z020.datum993.exponent Elkies28.K28Z020.datum994.exponent
    Elkies28.K28Z020.datum992.root Elkies28.K28Z020.datum993.root Elkies28.K28Z020.datum994.root
    68409 68410 68411
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum992 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum992 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum992 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum992 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum992 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68409, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum993 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum993 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum993 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum993 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum993 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68410, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum994 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum994 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum994 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum994 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum994 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68411, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145043) =
      [(68409, 2), (68410, 2), (68411, 2)])

/-- Fully split scalar CSR row 145044, above 863299. -/
theorem row_145044 : ordinaryPi (FullData.A.row (145044 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 863299) := ⟨Elkies28.K28Z020.datum997.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145044 : Fin 149155) 863299
    Elkies28.K28Z020.datum997.translatedRoot Elkies28.K28Z020.datum998.translatedRoot Elkies28.K28Z020.datum999.translatedRoot
    Elkies28.K28Z020.datum997.exponent Elkies28.K28Z020.datum998.exponent Elkies28.K28Z020.datum999.exponent
    Elkies28.K28Z020.datum997.root Elkies28.K28Z020.datum998.root Elkies28.K28Z020.datum999.root
    68414 68415 68416
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum997 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum997 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum997 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum997 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum997 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68414, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum998 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum998 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum998 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum998 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum998 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68415, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum999 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum999 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum999 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum999 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum999 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68416, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145044) =
      [(68414, 2), (68415, 2), (68416, 2)])

/-- Fully split scalar CSR row 145045, above 863363. -/
theorem row_145045 : ordinaryPi (FullData.A.row (145045 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 863363) := ⟨Elkies28.K28Z021.datum000.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145045 : Fin 149155) 863363
    Elkies28.K28Z021.datum000.translatedRoot Elkies28.K28Z021.datum001.translatedRoot Elkies28.K28Z021.datum002.translatedRoot
    Elkies28.K28Z021.datum000.exponent Elkies28.K28Z021.datum001.exponent Elkies28.K28Z021.datum002.exponent
    Elkies28.K28Z021.datum000.root Elkies28.K28Z021.datum001.root Elkies28.K28Z021.datum002.root
    68417 68418 68419
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum000 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum000 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum000 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68417, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum001 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum001 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum001 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68418, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum002 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum002 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum002 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68419, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145045) =
      [(68417, 2), (68418, 2), (68419, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
