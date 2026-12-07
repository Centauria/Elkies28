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
/-- Fully split scalar CSR row 142546, above 660409. -/
theorem row_142546 : ordinaryPi (FullData.A.row (142546 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 660409) := ⟨Elkies28.K28Z006.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142546 : Fin 149155) 660409
    Elkies28.K28Z006.datum007.translatedRoot Elkies28.K28Z006.datum008.translatedRoot Elkies28.K28Z006.datum009.translatedRoot
    Elkies28.K28Z006.datum007.exponent Elkies28.K28Z006.datum008.exponent Elkies28.K28Z006.datum009.exponent
    Elkies28.K28Z006.datum007.root Elkies28.K28Z006.datum008.root Elkies28.K28Z006.datum009.root
    53424 53425 53426
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum007 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum007 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum007 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53424, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum008 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum008 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum008 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53425, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum009 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum009 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum009 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53426, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142546) =
      [(53424, 2), (53425, 2), (53426, 2)])

/-- Fully split scalar CSR row 142547, above 660503. -/
theorem row_142547 : ordinaryPi (FullData.A.row (142547 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 660503) := ⟨Elkies28.K28Z006.datum011.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142547 : Fin 149155) 660503
    Elkies28.K28Z006.datum011.translatedRoot Elkies28.K28Z006.datum012.translatedRoot Elkies28.K28Z006.datum013.translatedRoot
    Elkies28.K28Z006.datum011.exponent Elkies28.K28Z006.datum012.exponent Elkies28.K28Z006.datum013.exponent
    Elkies28.K28Z006.datum011.root Elkies28.K28Z006.datum012.root Elkies28.K28Z006.datum013.root
    53428 53429 53430
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum011 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum011 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum011 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53428, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum012 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum012 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum012 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53429, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum013 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum013 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum013 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53430, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142547) =
      [(53428, 2), (53429, 2), (53430, 2)])

/-- Fully split scalar CSR row 142548, above 660617. -/
theorem row_142548 : ordinaryPi (FullData.A.row (142548 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 660617) := ⟨Elkies28.K28Z006.datum023.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142548 : Fin 149155) 660617
    Elkies28.K28Z006.datum023.translatedRoot Elkies28.K28Z006.datum024.translatedRoot Elkies28.K28Z006.datum025.translatedRoot
    Elkies28.K28Z006.datum023.exponent Elkies28.K28Z006.datum024.exponent Elkies28.K28Z006.datum025.exponent
    Elkies28.K28Z006.datum023.root Elkies28.K28Z006.datum024.root Elkies28.K28Z006.datum025.root
    53440 53441 53442
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum023 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum023 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum023 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53440, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum024 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum024 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum024 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53441, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum025 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum025 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum025 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53442, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142548) =
      [(53440, 2), (53441, 2), (53442, 2)])

/-- Fully split scalar CSR row 142549, above 660659. -/
theorem row_142549 : ordinaryPi (FullData.A.row (142549 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 660659) := ⟨Elkies28.K28Z006.datum028.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142549 : Fin 149155) 660659
    Elkies28.K28Z006.datum028.translatedRoot Elkies28.K28Z006.datum029.translatedRoot Elkies28.K28Z006.datum030.translatedRoot
    Elkies28.K28Z006.datum028.exponent Elkies28.K28Z006.datum029.exponent Elkies28.K28Z006.datum030.exponent
    Elkies28.K28Z006.datum028.root Elkies28.K28Z006.datum029.root Elkies28.K28Z006.datum030.root
    53445 53446 53447
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum028 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum028 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum028 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53445, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum029 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum029 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum029 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53446, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum030 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum030 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum030 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53447, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142549) =
      [(53445, 2), (53446, 2), (53447, 2)])

/-- Fully split scalar CSR row 142550, above 660719. -/
theorem row_142550 : ordinaryPi (FullData.A.row (142550 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 660719) := ⟨Elkies28.K28Z006.datum032.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142550 : Fin 149155) 660719
    Elkies28.K28Z006.datum032.translatedRoot Elkies28.K28Z006.datum033.translatedRoot Elkies28.K28Z006.datum034.translatedRoot
    Elkies28.K28Z006.datum032.exponent Elkies28.K28Z006.datum033.exponent Elkies28.K28Z006.datum034.exponent
    Elkies28.K28Z006.datum032.root Elkies28.K28Z006.datum033.root Elkies28.K28Z006.datum034.root
    53449 53450 53451
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum032 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum032 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum032 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53449, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum033 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum033 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum033 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53450, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum034 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum034 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum034 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53451, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142550) =
      [(53449, 2), (53450, 2), (53451, 2)])

/-- Fully split scalar CSR row 142551, above 660731. -/
theorem row_142551 : ordinaryPi (FullData.A.row (142551 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 660731) := ⟨Elkies28.K28Z006.datum035.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142551 : Fin 149155) 660731
    Elkies28.K28Z006.datum035.translatedRoot Elkies28.K28Z006.datum036.translatedRoot Elkies28.K28Z006.datum037.translatedRoot
    Elkies28.K28Z006.datum035.exponent Elkies28.K28Z006.datum036.exponent Elkies28.K28Z006.datum037.exponent
    Elkies28.K28Z006.datum035.root Elkies28.K28Z006.datum036.root Elkies28.K28Z006.datum037.root
    53452 53453 53454
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum035 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum035 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum035 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53452, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum036 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum036 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum036 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53453, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum037 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum037 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum037 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53454, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142551) =
      [(53452, 2), (53453, 2), (53454, 2)])

/-- Fully split scalar CSR row 142552, above 660787. -/
theorem row_142552 : ordinaryPi (FullData.A.row (142552 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 660787) := ⟨Elkies28.K28Z006.datum038.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142552 : Fin 149155) 660787
    Elkies28.K28Z006.datum038.translatedRoot Elkies28.K28Z006.datum039.translatedRoot Elkies28.K28Z006.datum040.translatedRoot
    Elkies28.K28Z006.datum038.exponent Elkies28.K28Z006.datum039.exponent Elkies28.K28Z006.datum040.exponent
    Elkies28.K28Z006.datum038.root Elkies28.K28Z006.datum039.root Elkies28.K28Z006.datum040.root
    53455 53456 53457
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum038 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum038 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum038 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53455, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum039 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum039 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum039 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53456, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum040 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum040 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum040 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53457, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142552) =
      [(53455, 2), (53456, 2), (53457, 2)])

/-- Fully split scalar CSR row 142553, above 660799. -/
theorem row_142553 : ordinaryPi (FullData.A.row (142553 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 660799) := ⟨Elkies28.K28Z006.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142553 : Fin 149155) 660799
    Elkies28.K28Z006.datum041.translatedRoot Elkies28.K28Z006.datum042.translatedRoot Elkies28.K28Z006.datum043.translatedRoot
    Elkies28.K28Z006.datum041.exponent Elkies28.K28Z006.datum042.exponent Elkies28.K28Z006.datum043.exponent
    Elkies28.K28Z006.datum041.root Elkies28.K28Z006.datum042.root Elkies28.K28Z006.datum043.root
    53458 53459 53460
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum041 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum041 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum041 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53458, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum042 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum042 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum042 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53459, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum043 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum043 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum043 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53460, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142553) =
      [(53458, 2), (53459, 2), (53460, 2)])

/-- Fully split scalar CSR row 142554, above 660817. -/
theorem row_142554 : ordinaryPi (FullData.A.row (142554 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 660817) := ⟨Elkies28.K28Z006.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142554 : Fin 149155) 660817
    Elkies28.K28Z006.datum046.translatedRoot Elkies28.K28Z006.datum047.translatedRoot Elkies28.K28Z006.datum048.translatedRoot
    Elkies28.K28Z006.datum046.exponent Elkies28.K28Z006.datum047.exponent Elkies28.K28Z006.datum048.exponent
    Elkies28.K28Z006.datum046.root Elkies28.K28Z006.datum047.root Elkies28.K28Z006.datum048.root
    53463 53464 53465
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum046 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum046 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum046 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53463, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum047 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum047 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum047 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53464, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum048 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum048 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum048 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53465, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142554) =
      [(53463, 2), (53464, 2), (53465, 2)])

/-- Fully split scalar CSR row 142555, above 660973. -/
theorem row_142555 : ordinaryPi (FullData.A.row (142555 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 660973) := ⟨Elkies28.K28Z006.datum057.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142555 : Fin 149155) 660973
    Elkies28.K28Z006.datum057.translatedRoot Elkies28.K28Z006.datum058.translatedRoot Elkies28.K28Z006.datum059.translatedRoot
    Elkies28.K28Z006.datum057.exponent Elkies28.K28Z006.datum058.exponent Elkies28.K28Z006.datum059.exponent
    Elkies28.K28Z006.datum057.root Elkies28.K28Z006.datum058.root Elkies28.K28Z006.datum059.root
    53474 53475 53476
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum057 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum057 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum057 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53474, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum058 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum058 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum058 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53475, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum059 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum059 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum059 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53476, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142555) =
      [(53474, 2), (53475, 2), (53476, 2)])

/-- Fully split scalar CSR row 142556, above 661019. -/
theorem row_142556 : ordinaryPi (FullData.A.row (142556 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 661019) := ⟨Elkies28.K28Z006.datum062.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142556 : Fin 149155) 661019
    Elkies28.K28Z006.datum062.translatedRoot Elkies28.K28Z006.datum063.translatedRoot Elkies28.K28Z006.datum064.translatedRoot
    Elkies28.K28Z006.datum062.exponent Elkies28.K28Z006.datum063.exponent Elkies28.K28Z006.datum064.exponent
    Elkies28.K28Z006.datum062.root Elkies28.K28Z006.datum063.root Elkies28.K28Z006.datum064.root
    53479 53480 53481
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum062 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum062 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum062 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53479, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum063 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum063 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum063 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53480, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum064 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum064 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum064 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53481, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142556) =
      [(53479, 2), (53480, 2), (53481, 2)])

/-- Fully split scalar CSR row 142557, above 661103. -/
theorem row_142557 : ordinaryPi (FullData.A.row (142557 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 661103) := ⟨Elkies28.K28Z006.datum069.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142557 : Fin 149155) 661103
    Elkies28.K28Z006.datum069.translatedRoot Elkies28.K28Z006.datum070.translatedRoot Elkies28.K28Z006.datum071.translatedRoot
    Elkies28.K28Z006.datum069.exponent Elkies28.K28Z006.datum070.exponent Elkies28.K28Z006.datum071.exponent
    Elkies28.K28Z006.datum069.root Elkies28.K28Z006.datum070.root Elkies28.K28Z006.datum071.root
    53486 53487 53488
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum069 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum069 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum069 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53486, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum070 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum070 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum070 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53487, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum071 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum071 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum071 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53488, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142557) =
      [(53486, 2), (53487, 2), (53488, 2)])

/-- Fully split scalar CSR row 142558, above 661121. -/
theorem row_142558 : ordinaryPi (FullData.A.row (142558 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 661121) := ⟨Elkies28.K28Z006.datum074.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142558 : Fin 149155) 661121
    Elkies28.K28Z006.datum074.translatedRoot Elkies28.K28Z006.datum075.translatedRoot Elkies28.K28Z006.datum076.translatedRoot
    Elkies28.K28Z006.datum074.exponent Elkies28.K28Z006.datum075.exponent Elkies28.K28Z006.datum076.exponent
    Elkies28.K28Z006.datum074.root Elkies28.K28Z006.datum075.root Elkies28.K28Z006.datum076.root
    53491 53492 53493
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum074 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum074 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum074 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53491, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum075 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum075 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum075 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53492, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum076 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum076 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum076 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53493, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142558) =
      [(53491, 2), (53492, 2), (53493, 2)])

/-- Fully split scalar CSR row 142559, above 661327. -/
theorem row_142559 : ordinaryPi (FullData.A.row (142559 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 661327) := ⟨Elkies28.K28Z006.datum086.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142559 : Fin 149155) 661327
    Elkies28.K28Z006.datum086.translatedRoot Elkies28.K28Z006.datum087.translatedRoot Elkies28.K28Z006.datum088.translatedRoot
    Elkies28.K28Z006.datum086.exponent Elkies28.K28Z006.datum087.exponent Elkies28.K28Z006.datum088.exponent
    Elkies28.K28Z006.datum086.root Elkies28.K28Z006.datum087.root Elkies28.K28Z006.datum088.root
    53503 53504 53505
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum086 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum086 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum086 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53503, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum087 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum087 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum087 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53504, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum088 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum088 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum088 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53505, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142559) =
      [(53503, 2), (53504, 2), (53505, 2)])

/-- Fully split scalar CSR row 142560, above 661373. -/
theorem row_142560 : ordinaryPi (FullData.A.row (142560 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 661373) := ⟨Elkies28.K28Z006.datum090.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142560 : Fin 149155) 661373
    Elkies28.K28Z006.datum090.translatedRoot Elkies28.K28Z006.datum091.translatedRoot Elkies28.K28Z006.datum092.translatedRoot
    Elkies28.K28Z006.datum090.exponent Elkies28.K28Z006.datum091.exponent Elkies28.K28Z006.datum092.exponent
    Elkies28.K28Z006.datum090.root Elkies28.K28Z006.datum091.root Elkies28.K28Z006.datum092.root
    53507 53508 53509
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum090 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum090 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum090 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53507, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum091 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum091 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum091 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53508, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum092 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum092 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum092 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53509, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142560) =
      [(53507, 2), (53508, 2), (53509, 2)])

/-- Fully split scalar CSR row 142561, above 661417. -/
theorem row_142561 : ordinaryPi (FullData.A.row (142561 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 661417) := ⟨Elkies28.K28Z006.datum094.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142561 : Fin 149155) 661417
    Elkies28.K28Z006.datum094.translatedRoot Elkies28.K28Z006.datum095.translatedRoot Elkies28.K28Z006.datum096.translatedRoot
    Elkies28.K28Z006.datum094.exponent Elkies28.K28Z006.datum095.exponent Elkies28.K28Z006.datum096.exponent
    Elkies28.K28Z006.datum094.root Elkies28.K28Z006.datum095.root Elkies28.K28Z006.datum096.root
    53511 53512 53513
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum094 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum094 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum094 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53511, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum095 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum095 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum095 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53512, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum096 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum096 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum096 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53513, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142561) =
      [(53511, 2), (53512, 2), (53513, 2)])

/-- Fully split scalar CSR row 142562, above 661481. -/
theorem row_142562 : ordinaryPi (FullData.A.row (142562 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 661481) := ⟨Elkies28.K28Z006.datum099.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142562 : Fin 149155) 661481
    Elkies28.K28Z006.datum099.translatedRoot Elkies28.K28Z006.datum100.translatedRoot Elkies28.K28Z006.datum101.translatedRoot
    Elkies28.K28Z006.datum099.exponent Elkies28.K28Z006.datum100.exponent Elkies28.K28Z006.datum101.exponent
    Elkies28.K28Z006.datum099.root Elkies28.K28Z006.datum100.root Elkies28.K28Z006.datum101.root
    53516 53517 53518
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum099 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum099 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum099 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53516, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum100 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum100 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum100 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53517, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum101 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum101 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum101 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53518, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142562) =
      [(53516, 2), (53517, 2), (53518, 2)])

/-- Fully split scalar CSR row 142563, above 661513. -/
theorem row_142563 : ordinaryPi (FullData.A.row (142563 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 661513) := ⟨Elkies28.K28Z006.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142563 : Fin 149155) 661513
    Elkies28.K28Z006.datum103.translatedRoot Elkies28.K28Z006.datum104.translatedRoot Elkies28.K28Z006.datum105.translatedRoot
    Elkies28.K28Z006.datum103.exponent Elkies28.K28Z006.datum104.exponent Elkies28.K28Z006.datum105.exponent
    Elkies28.K28Z006.datum103.root Elkies28.K28Z006.datum104.root Elkies28.K28Z006.datum105.root
    53520 53521 53522
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum103 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum103 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum103 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53520, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum104 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum104 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum104 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53521, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum105 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum105 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum105 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53522, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142563) =
      [(53520, 2), (53521, 2), (53522, 2)])

/-- Fully split scalar CSR row 142564, above 661541. -/
theorem row_142564 : ordinaryPi (FullData.A.row (142564 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 661541) := ⟨Elkies28.K28Z006.datum107.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142564 : Fin 149155) 661541
    Elkies28.K28Z006.datum107.translatedRoot Elkies28.K28Z006.datum108.translatedRoot Elkies28.K28Z006.datum109.translatedRoot
    Elkies28.K28Z006.datum107.exponent Elkies28.K28Z006.datum108.exponent Elkies28.K28Z006.datum109.exponent
    Elkies28.K28Z006.datum107.root Elkies28.K28Z006.datum108.root Elkies28.K28Z006.datum109.root
    53524 53525 53526
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum107 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum107 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum107 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53524, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum108 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum108 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum108 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53525, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum109 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum109 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum109 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53526, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142564) =
      [(53524, 2), (53525, 2), (53526, 2)])

/-- Fully split scalar CSR row 142565, above 661603. -/
theorem row_142565 : ordinaryPi (FullData.A.row (142565 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 661603) := ⟨Elkies28.K28Z006.datum111.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142565 : Fin 149155) 661603
    Elkies28.K28Z006.datum111.translatedRoot Elkies28.K28Z006.datum112.translatedRoot Elkies28.K28Z006.datum113.translatedRoot
    Elkies28.K28Z006.datum111.exponent Elkies28.K28Z006.datum112.exponent Elkies28.K28Z006.datum113.exponent
    Elkies28.K28Z006.datum111.root Elkies28.K28Z006.datum112.root Elkies28.K28Z006.datum113.root
    53528 53529 53530
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum111 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum111 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum111 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53528, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum112 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum112 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum112 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53529, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum113 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum113 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum113 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53530, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142565) =
      [(53528, 2), (53529, 2), (53530, 2)])

/-- Fully split scalar CSR row 142566, above 661613. -/
theorem row_142566 : ordinaryPi (FullData.A.row (142566 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 661613) := ⟨Elkies28.K28Z006.datum114.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142566 : Fin 149155) 661613
    Elkies28.K28Z006.datum114.translatedRoot Elkies28.K28Z006.datum115.translatedRoot Elkies28.K28Z006.datum116.translatedRoot
    Elkies28.K28Z006.datum114.exponent Elkies28.K28Z006.datum115.exponent Elkies28.K28Z006.datum116.exponent
    Elkies28.K28Z006.datum114.root Elkies28.K28Z006.datum115.root Elkies28.K28Z006.datum116.root
    53531 53532 53533
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum114 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum114 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum114 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53531, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum115 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum115 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum115 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53532, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum116 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum116 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum116 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53533, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142566) =
      [(53531, 2), (53532, 2), (53533, 2)])

/-- Fully split scalar CSR row 142567, above 661621. -/
theorem row_142567 : ordinaryPi (FullData.A.row (142567 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 661621) := ⟨Elkies28.K28Z006.datum117.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142567 : Fin 149155) 661621
    Elkies28.K28Z006.datum117.translatedRoot Elkies28.K28Z006.datum118.translatedRoot Elkies28.K28Z006.datum119.translatedRoot
    Elkies28.K28Z006.datum117.exponent Elkies28.K28Z006.datum118.exponent Elkies28.K28Z006.datum119.exponent
    Elkies28.K28Z006.datum117.root Elkies28.K28Z006.datum118.root Elkies28.K28Z006.datum119.root
    53534 53535 53536
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum117 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum117 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum117 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53534, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum118 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum118 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum118 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53535, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum119 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum119 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum119 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53536, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142567) =
      [(53534, 2), (53535, 2), (53536, 2)])

/-- Fully split scalar CSR row 142568, above 661673. -/
theorem row_142568 : ordinaryPi (FullData.A.row (142568 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 661673) := ⟨Elkies28.K28Z006.datum121.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142568 : Fin 149155) 661673
    Elkies28.K28Z006.datum121.translatedRoot Elkies28.K28Z006.datum122.translatedRoot Elkies28.K28Z006.datum123.translatedRoot
    Elkies28.K28Z006.datum121.exponent Elkies28.K28Z006.datum122.exponent Elkies28.K28Z006.datum123.exponent
    Elkies28.K28Z006.datum121.root Elkies28.K28Z006.datum122.root Elkies28.K28Z006.datum123.root
    53538 53539 53540
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum121 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum121 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum121 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53538, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum122 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum122 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum122 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53539, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum123 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum123 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum123 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53540, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142568) =
      [(53538, 2), (53539, 2), (53540, 2)])

/-- Fully split scalar CSR row 142569, above 661679. -/
theorem row_142569 : ordinaryPi (FullData.A.row (142569 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 661679) := ⟨Elkies28.K28Z006.datum124.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142569 : Fin 149155) 661679
    Elkies28.K28Z006.datum124.translatedRoot Elkies28.K28Z006.datum125.translatedRoot Elkies28.K28Z006.datum126.translatedRoot
    Elkies28.K28Z006.datum124.exponent Elkies28.K28Z006.datum125.exponent Elkies28.K28Z006.datum126.exponent
    Elkies28.K28Z006.datum124.root Elkies28.K28Z006.datum125.root Elkies28.K28Z006.datum126.root
    53541 53542 53543
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum124 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum124 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum124 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53541, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum125 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum125 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum125 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53542, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum126 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum126 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum126 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53543, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142569) =
      [(53541, 2), (53542, 2), (53543, 2)])

/-- Fully split scalar CSR row 142570, above 661823. -/
theorem row_142570 : ordinaryPi (FullData.A.row (142570 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 661823) := ⟨Elkies28.K28Z006.datum132.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142570 : Fin 149155) 661823
    Elkies28.K28Z006.datum132.translatedRoot Elkies28.K28Z006.datum133.translatedRoot Elkies28.K28Z006.datum134.translatedRoot
    Elkies28.K28Z006.datum132.exponent Elkies28.K28Z006.datum133.exponent Elkies28.K28Z006.datum134.exponent
    Elkies28.K28Z006.datum132.root Elkies28.K28Z006.datum133.root Elkies28.K28Z006.datum134.root
    53549 53550 53551
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum132 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum132 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum132 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53549, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum133 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum133 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum133 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53550, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum134 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum134 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum134 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53551, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142570) =
      [(53549, 2), (53550, 2), (53551, 2)])

/-- Fully split scalar CSR row 142571, above 661909. -/
theorem row_142571 : ordinaryPi (FullData.A.row (142571 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 661909) := ⟨Elkies28.K28Z006.datum141.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142571 : Fin 149155) 661909
    Elkies28.K28Z006.datum141.translatedRoot Elkies28.K28Z006.datum142.translatedRoot Elkies28.K28Z006.datum143.translatedRoot
    Elkies28.K28Z006.datum141.exponent Elkies28.K28Z006.datum142.exponent Elkies28.K28Z006.datum143.exponent
    Elkies28.K28Z006.datum141.root Elkies28.K28Z006.datum142.root Elkies28.K28Z006.datum143.root
    53558 53559 53560
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum141 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum141 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum141 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53558, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum142 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum142 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum142 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53559, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum143 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum143 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum143 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53560, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142571) =
      [(53558, 2), (53559, 2), (53560, 2)])

/-- Fully split scalar CSR row 142572, above 662029. -/
theorem row_142572 : ordinaryPi (FullData.A.row (142572 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 662029) := ⟨Elkies28.K28Z006.datum150.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142572 : Fin 149155) 662029
    Elkies28.K28Z006.datum150.translatedRoot Elkies28.K28Z006.datum151.translatedRoot Elkies28.K28Z006.datum152.translatedRoot
    Elkies28.K28Z006.datum150.exponent Elkies28.K28Z006.datum151.exponent Elkies28.K28Z006.datum152.exponent
    Elkies28.K28Z006.datum150.root Elkies28.K28Z006.datum151.root Elkies28.K28Z006.datum152.root
    53567 53568 53569
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum150 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum150 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum150 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53567, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum151 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum151 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum151 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53568, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum152 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum152 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum152 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53569, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142572) =
      [(53567, 2), (53568, 2), (53569, 2)])

/-- Fully split scalar CSR row 142573, above 662107. -/
theorem row_142573 : ordinaryPi (FullData.A.row (142573 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 662107) := ⟨Elkies28.K28Z006.datum156.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142573 : Fin 149155) 662107
    Elkies28.K28Z006.datum156.translatedRoot Elkies28.K28Z006.datum157.translatedRoot Elkies28.K28Z006.datum158.translatedRoot
    Elkies28.K28Z006.datum156.exponent Elkies28.K28Z006.datum157.exponent Elkies28.K28Z006.datum158.exponent
    Elkies28.K28Z006.datum156.root Elkies28.K28Z006.datum157.root Elkies28.K28Z006.datum158.root
    53573 53574 53575
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum156 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum156 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum156 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53573, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum157 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum157 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum157 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53574, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum158 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum158 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum158 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53575, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142573) =
      [(53573, 2), (53574, 2), (53575, 2)])

/-- Fully split scalar CSR row 142574, above 662287. -/
theorem row_142574 : ordinaryPi (FullData.A.row (142574 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 662287) := ⟨Elkies28.K28Z006.datum166.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142574 : Fin 149155) 662287
    Elkies28.K28Z006.datum166.translatedRoot Elkies28.K28Z006.datum167.translatedRoot Elkies28.K28Z006.datum168.translatedRoot
    Elkies28.K28Z006.datum166.exponent Elkies28.K28Z006.datum167.exponent Elkies28.K28Z006.datum168.exponent
    Elkies28.K28Z006.datum166.root Elkies28.K28Z006.datum167.root Elkies28.K28Z006.datum168.root
    53583 53584 53585
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum166 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum166 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum166 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53583, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum167 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum167 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum167 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53584, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum168 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum168 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum168 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53585, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142574) =
      [(53583, 2), (53584, 2), (53585, 2)])

/-- Fully split scalar CSR row 142575, above 662327. -/
theorem row_142575 : ordinaryPi (FullData.A.row (142575 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 662327) := ⟨Elkies28.K28Z006.datum170.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142575 : Fin 149155) 662327
    Elkies28.K28Z006.datum170.translatedRoot Elkies28.K28Z006.datum171.translatedRoot Elkies28.K28Z006.datum172.translatedRoot
    Elkies28.K28Z006.datum170.exponent Elkies28.K28Z006.datum171.exponent Elkies28.K28Z006.datum172.exponent
    Elkies28.K28Z006.datum170.root Elkies28.K28Z006.datum171.root Elkies28.K28Z006.datum172.root
    53587 53588 53589
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum170 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum170 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum170 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53587, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum171 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum171 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum171 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53588, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum172 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum172 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum172 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53589, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142575) =
      [(53587, 2), (53588, 2), (53589, 2)])

/-- Fully split scalar CSR row 142576, above 662369. -/
theorem row_142576 : ordinaryPi (FullData.A.row (142576 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 662369) := ⟨Elkies28.K28Z006.datum177.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142576 : Fin 149155) 662369
    Elkies28.K28Z006.datum177.translatedRoot Elkies28.K28Z006.datum178.translatedRoot Elkies28.K28Z006.datum179.translatedRoot
    Elkies28.K28Z006.datum177.exponent Elkies28.K28Z006.datum178.exponent Elkies28.K28Z006.datum179.exponent
    Elkies28.K28Z006.datum177.root Elkies28.K28Z006.datum178.root Elkies28.K28Z006.datum179.root
    53594 53595 53596
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum177 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum177 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum177 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53594, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum178 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum178 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum178 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53595, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum179 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum179 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum179 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53596, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142576) =
      [(53594, 2), (53595, 2), (53596, 2)])

/-- Fully split scalar CSR row 142577, above 662527. -/
theorem row_142577 : ordinaryPi (FullData.A.row (142577 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 662527) := ⟨Elkies28.K28Z006.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142577 : Fin 149155) 662527
    Elkies28.K28Z006.datum185.translatedRoot Elkies28.K28Z006.datum186.translatedRoot Elkies28.K28Z006.datum187.translatedRoot
    Elkies28.K28Z006.datum185.exponent Elkies28.K28Z006.datum186.exponent Elkies28.K28Z006.datum187.exponent
    Elkies28.K28Z006.datum185.root Elkies28.K28Z006.datum186.root Elkies28.K28Z006.datum187.root
    53602 53603 53604
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum185 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum185 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum185 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53602, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum186 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum186 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum186 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53603, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum187 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum187 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum187 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53604, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142577) =
      [(53602, 2), (53603, 2), (53604, 2)])

/-- Fully split scalar CSR row 142578, above 662671. -/
theorem row_142578 : ordinaryPi (FullData.A.row (142578 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 662671) := ⟨Elkies28.K28Z006.datum194.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142578 : Fin 149155) 662671
    Elkies28.K28Z006.datum194.translatedRoot Elkies28.K28Z006.datum195.translatedRoot Elkies28.K28Z006.datum196.translatedRoot
    Elkies28.K28Z006.datum194.exponent Elkies28.K28Z006.datum195.exponent Elkies28.K28Z006.datum196.exponent
    Elkies28.K28Z006.datum194.root Elkies28.K28Z006.datum195.root Elkies28.K28Z006.datum196.root
    53611 53612 53613
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum194 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum194 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum194 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53611, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum195 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum195 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum195 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53612, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum196 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum196 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum196 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53613, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142578) =
      [(53611, 2), (53612, 2), (53613, 2)])

/-- Fully split scalar CSR row 142579, above 662681. -/
theorem row_142579 : ordinaryPi (FullData.A.row (142579 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 662681) := ⟨Elkies28.K28Z006.datum197.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142579 : Fin 149155) 662681
    Elkies28.K28Z006.datum197.translatedRoot Elkies28.K28Z006.datum198.translatedRoot Elkies28.K28Z006.datum199.translatedRoot
    Elkies28.K28Z006.datum197.exponent Elkies28.K28Z006.datum198.exponent Elkies28.K28Z006.datum199.exponent
    Elkies28.K28Z006.datum197.root Elkies28.K28Z006.datum198.root Elkies28.K28Z006.datum199.root
    53614 53615 53616
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum197 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum197 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum197 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53614, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum198 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum198 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum198 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53615, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum199 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum199 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum199 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53616, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142579) =
      [(53614, 2), (53615, 2), (53616, 2)])

/-- Fully split scalar CSR row 142580, above 662899. -/
theorem row_142580 : ordinaryPi (FullData.A.row (142580 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 662899) := ⟨Elkies28.K28Z006.datum212.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142580 : Fin 149155) 662899
    Elkies28.K28Z006.datum212.translatedRoot Elkies28.K28Z006.datum213.translatedRoot Elkies28.K28Z006.datum214.translatedRoot
    Elkies28.K28Z006.datum212.exponent Elkies28.K28Z006.datum213.exponent Elkies28.K28Z006.datum214.exponent
    Elkies28.K28Z006.datum212.root Elkies28.K28Z006.datum213.root Elkies28.K28Z006.datum214.root
    53629 53630 53631
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum212 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum212 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum212 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53629, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum213 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum213 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum213 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53630, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum214 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum214 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum214 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53631, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142580) =
      [(53629, 2), (53630, 2), (53631, 2)])

/-- Fully split scalar CSR row 142581, above 662939. -/
theorem row_142581 : ordinaryPi (FullData.A.row (142581 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 662939) := ⟨Elkies28.K28Z006.datum216.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142581 : Fin 149155) 662939
    Elkies28.K28Z006.datum216.translatedRoot Elkies28.K28Z006.datum217.translatedRoot Elkies28.K28Z006.datum218.translatedRoot
    Elkies28.K28Z006.datum216.exponent Elkies28.K28Z006.datum217.exponent Elkies28.K28Z006.datum218.exponent
    Elkies28.K28Z006.datum216.root Elkies28.K28Z006.datum217.root Elkies28.K28Z006.datum218.root
    53633 53634 53635
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum216 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum216 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum216 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53633, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum217 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum217 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum217 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53634, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum218 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum218 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum218 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53635, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142581) =
      [(53633, 2), (53634, 2), (53635, 2)])

/-- Fully split scalar CSR row 142582, above 662947. -/
theorem row_142582 : ordinaryPi (FullData.A.row (142582 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 662947) := ⟨Elkies28.K28Z006.datum219.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142582 : Fin 149155) 662947
    Elkies28.K28Z006.datum219.translatedRoot Elkies28.K28Z006.datum220.translatedRoot Elkies28.K28Z006.datum221.translatedRoot
    Elkies28.K28Z006.datum219.exponent Elkies28.K28Z006.datum220.exponent Elkies28.K28Z006.datum221.exponent
    Elkies28.K28Z006.datum219.root Elkies28.K28Z006.datum220.root Elkies28.K28Z006.datum221.root
    53636 53637 53638
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum219 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum219 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum219 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53636, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum220 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum220 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum220 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53637, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum221 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum221 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum221 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53638, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142582) =
      [(53636, 2), (53637, 2), (53638, 2)])

/-- Fully split scalar CSR row 142583, above 662957. -/
theorem row_142583 : ordinaryPi (FullData.A.row (142583 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 662957) := ⟨Elkies28.K28Z006.datum222.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142583 : Fin 149155) 662957
    Elkies28.K28Z006.datum222.translatedRoot Elkies28.K28Z006.datum223.translatedRoot Elkies28.K28Z006.datum224.translatedRoot
    Elkies28.K28Z006.datum222.exponent Elkies28.K28Z006.datum223.exponent Elkies28.K28Z006.datum224.exponent
    Elkies28.K28Z006.datum222.root Elkies28.K28Z006.datum223.root Elkies28.K28Z006.datum224.root
    53639 53640 53641
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum222 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum222 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum222 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53639, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum223 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum223 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum223 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53640, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum224 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum224 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum224 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53641, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142583) =
      [(53639, 2), (53640, 2), (53641, 2)])

/-- Fully split scalar CSR row 142584, above 663049. -/
theorem row_142584 : ordinaryPi (FullData.A.row (142584 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 663049) := ⟨Elkies28.K28Z006.datum228.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142584 : Fin 149155) 663049
    Elkies28.K28Z006.datum228.translatedRoot Elkies28.K28Z006.datum229.translatedRoot Elkies28.K28Z006.datum230.translatedRoot
    Elkies28.K28Z006.datum228.exponent Elkies28.K28Z006.datum229.exponent Elkies28.K28Z006.datum230.exponent
    Elkies28.K28Z006.datum228.root Elkies28.K28Z006.datum229.root Elkies28.K28Z006.datum230.root
    53645 53646 53647
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum228 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum228 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum228 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53645, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum229 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum229 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum229 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53646, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum230 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum230 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum230 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53647, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142584) =
      [(53645, 2), (53646, 2), (53647, 2)])

/-- Fully split scalar CSR row 142585, above 663241. -/
theorem row_142585 : ordinaryPi (FullData.A.row (142585 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 663241) := ⟨Elkies28.K28Z006.datum238.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142585 : Fin 149155) 663241
    Elkies28.K28Z006.datum238.translatedRoot Elkies28.K28Z006.datum239.translatedRoot Elkies28.K28Z006.datum240.translatedRoot
    Elkies28.K28Z006.datum238.exponent Elkies28.K28Z006.datum239.exponent Elkies28.K28Z006.datum240.exponent
    Elkies28.K28Z006.datum238.root Elkies28.K28Z006.datum239.root Elkies28.K28Z006.datum240.root
    53655 53656 53657
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum238 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum238 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum238 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53655, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum239 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum239 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum239 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53656, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum240 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum240 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum240 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53657, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142585) =
      [(53655, 2), (53656, 2), (53657, 2)])

/-- Fully split scalar CSR row 142586, above 663409. -/
theorem row_142586 : ordinaryPi (FullData.A.row (142586 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 663409) := ⟨Elkies28.K28Z006.datum249.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142586 : Fin 149155) 663409
    Elkies28.K28Z006.datum249.translatedRoot Elkies28.K28Z006.datum250.translatedRoot Elkies28.K28Z006.datum251.translatedRoot
    Elkies28.K28Z006.datum249.exponent Elkies28.K28Z006.datum250.exponent Elkies28.K28Z006.datum251.exponent
    Elkies28.K28Z006.datum249.root Elkies28.K28Z006.datum250.root Elkies28.K28Z006.datum251.root
    53666 53667 53668
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum249 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum249 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum249 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53666, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum250 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum250 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum250 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53667, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum251 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum251 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum251 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53668, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142586) =
      [(53666, 2), (53667, 2), (53668, 2)])

/-- Fully split scalar CSR row 142587, above 663787. -/
theorem row_142587 : ordinaryPi (FullData.A.row (142587 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 663787) := ⟨Elkies28.K28Z006.datum266.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142587 : Fin 149155) 663787
    Elkies28.K28Z006.datum266.translatedRoot Elkies28.K28Z006.datum267.translatedRoot Elkies28.K28Z006.datum268.translatedRoot
    Elkies28.K28Z006.datum266.exponent Elkies28.K28Z006.datum267.exponent Elkies28.K28Z006.datum268.exponent
    Elkies28.K28Z006.datum266.root Elkies28.K28Z006.datum267.root Elkies28.K28Z006.datum268.root
    53683 53684 53685
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum266 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum266 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum266 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53683, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum267 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum267 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum267 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53684, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum268 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum268 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum268 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53685, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142587) =
      [(53683, 2), (53684, 2), (53685, 2)])

/-- Fully split scalar CSR row 142588, above 663869. -/
theorem row_142588 : ordinaryPi (FullData.A.row (142588 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 663869) := ⟨Elkies28.K28Z006.datum271.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142588 : Fin 149155) 663869
    Elkies28.K28Z006.datum271.translatedRoot Elkies28.K28Z006.datum272.translatedRoot Elkies28.K28Z006.datum273.translatedRoot
    Elkies28.K28Z006.datum271.exponent Elkies28.K28Z006.datum272.exponent Elkies28.K28Z006.datum273.exponent
    Elkies28.K28Z006.datum271.root Elkies28.K28Z006.datum272.root Elkies28.K28Z006.datum273.root
    53688 53689 53690
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum271 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum271 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum271 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53688, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum272 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum272 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum272 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53689, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum273 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum273 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum273 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53690, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142588) =
      [(53688, 2), (53689, 2), (53690, 2)])

/-- Fully split scalar CSR row 142589, above 664123. -/
theorem row_142589 : ordinaryPi (FullData.A.row (142589 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 664123) := ⟨Elkies28.K28Z006.datum287.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142589 : Fin 149155) 664123
    Elkies28.K28Z006.datum287.translatedRoot Elkies28.K28Z006.datum288.translatedRoot Elkies28.K28Z006.datum289.translatedRoot
    Elkies28.K28Z006.datum287.exponent Elkies28.K28Z006.datum288.exponent Elkies28.K28Z006.datum289.exponent
    Elkies28.K28Z006.datum287.root Elkies28.K28Z006.datum288.root Elkies28.K28Z006.datum289.root
    53704 53705 53706
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum287 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum287 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum287 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53704, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum288 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum288 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum288 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53705, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum289 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum289 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum289 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53706, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142589) =
      [(53704, 2), (53705, 2), (53706, 2)])

/-- Fully split scalar CSR row 142590, above 664427. -/
theorem row_142590 : ordinaryPi (FullData.A.row (142590 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 664427) := ⟨Elkies28.K28Z006.datum300.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142590 : Fin 149155) 664427
    Elkies28.K28Z006.datum300.translatedRoot Elkies28.K28Z006.datum301.translatedRoot Elkies28.K28Z006.datum302.translatedRoot
    Elkies28.K28Z006.datum300.exponent Elkies28.K28Z006.datum301.exponent Elkies28.K28Z006.datum302.exponent
    Elkies28.K28Z006.datum300.root Elkies28.K28Z006.datum301.root Elkies28.K28Z006.datum302.root
    53717 53718 53719
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum300 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum300 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum300 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53717, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum301 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum301 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum301 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53718, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum302 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum302 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum302 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53719, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142590) =
      [(53717, 2), (53718, 2), (53719, 2)])

/-- Fully split scalar CSR row 142591, above 664459. -/
theorem row_142591 : ordinaryPi (FullData.A.row (142591 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 664459) := ⟨Elkies28.K28Z006.datum303.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142591 : Fin 149155) 664459
    Elkies28.K28Z006.datum303.translatedRoot Elkies28.K28Z006.datum304.translatedRoot Elkies28.K28Z006.datum305.translatedRoot
    Elkies28.K28Z006.datum303.exponent Elkies28.K28Z006.datum304.exponent Elkies28.K28Z006.datum305.exponent
    Elkies28.K28Z006.datum303.root Elkies28.K28Z006.datum304.root Elkies28.K28Z006.datum305.root
    53720 53721 53722
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum303 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum303 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum303 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53720, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum304 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum304 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum304 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53721, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum305 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum305 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum305 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53722, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142591) =
      [(53720, 2), (53721, 2), (53722, 2)])

/-- Fully split scalar CSR row 142592, above 664471. -/
theorem row_142592 : ordinaryPi (FullData.A.row (142592 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 664471) := ⟨Elkies28.K28Z006.datum306.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142592 : Fin 149155) 664471
    Elkies28.K28Z006.datum306.translatedRoot Elkies28.K28Z006.datum307.translatedRoot Elkies28.K28Z006.datum308.translatedRoot
    Elkies28.K28Z006.datum306.exponent Elkies28.K28Z006.datum307.exponent Elkies28.K28Z006.datum308.exponent
    Elkies28.K28Z006.datum306.root Elkies28.K28Z006.datum307.root Elkies28.K28Z006.datum308.root
    53723 53724 53725
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum306 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum306 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum306 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53723, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum307 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum307 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum307 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53724, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum308 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum308 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum308 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53725, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142592) =
      [(53723, 2), (53724, 2), (53725, 2)])

/-- Fully split scalar CSR row 142593, above 664511. -/
theorem row_142593 : ordinaryPi (FullData.A.row (142593 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 664511) := ⟨Elkies28.K28Z006.datum310.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142593 : Fin 149155) 664511
    Elkies28.K28Z006.datum310.translatedRoot Elkies28.K28Z006.datum311.translatedRoot Elkies28.K28Z006.datum312.translatedRoot
    Elkies28.K28Z006.datum310.exponent Elkies28.K28Z006.datum311.exponent Elkies28.K28Z006.datum312.exponent
    Elkies28.K28Z006.datum310.root Elkies28.K28Z006.datum311.root Elkies28.K28Z006.datum312.root
    53727 53728 53729
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum310 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum310 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum310 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53727, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum311 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum311 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum311 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53728, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum312 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum312 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum312 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53729, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142593) =
      [(53727, 2), (53728, 2), (53729, 2)])

/-- Fully split scalar CSR row 142594, above 664613. -/
theorem row_142594 : ordinaryPi (FullData.A.row (142594 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 664613) := ⟨Elkies28.K28Z006.datum317.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142594 : Fin 149155) 664613
    Elkies28.K28Z006.datum317.translatedRoot Elkies28.K28Z006.datum318.translatedRoot Elkies28.K28Z006.datum319.translatedRoot
    Elkies28.K28Z006.datum317.exponent Elkies28.K28Z006.datum318.exponent Elkies28.K28Z006.datum319.exponent
    Elkies28.K28Z006.datum317.root Elkies28.K28Z006.datum318.root Elkies28.K28Z006.datum319.root
    53734 53735 53736
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum317 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum317 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum317 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53734, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum318 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum318 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum318 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53735, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum319 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum319 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum319 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53736, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142594) =
      [(53734, 2), (53735, 2), (53736, 2)])

/-- Fully split scalar CSR row 142595, above 664667. -/
theorem row_142595 : ordinaryPi (FullData.A.row (142595 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 664667) := ⟨Elkies28.K28Z006.datum323.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142595 : Fin 149155) 664667
    Elkies28.K28Z006.datum323.translatedRoot Elkies28.K28Z006.datum324.translatedRoot Elkies28.K28Z006.datum325.translatedRoot
    Elkies28.K28Z006.datum323.exponent Elkies28.K28Z006.datum324.exponent Elkies28.K28Z006.datum325.exponent
    Elkies28.K28Z006.datum323.root Elkies28.K28Z006.datum324.root Elkies28.K28Z006.datum325.root
    53740 53741 53742
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum323 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum323 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum323 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53740, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum324 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum324 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum324 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53741, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum325 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum325 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum325 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53742, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142595) =
      [(53740, 2), (53741, 2), (53742, 2)])

/-- Fully split scalar CSR row 142596, above 664757. -/
theorem row_142596 : ordinaryPi (FullData.A.row (142596 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 664757) := ⟨Elkies28.K28Z006.datum328.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142596 : Fin 149155) 664757
    Elkies28.K28Z006.datum328.translatedRoot Elkies28.K28Z006.datum329.translatedRoot Elkies28.K28Z006.datum330.translatedRoot
    Elkies28.K28Z006.datum328.exponent Elkies28.K28Z006.datum329.exponent Elkies28.K28Z006.datum330.exponent
    Elkies28.K28Z006.datum328.root Elkies28.K28Z006.datum329.root Elkies28.K28Z006.datum330.root
    53745 53746 53747
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum328 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum328 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum328 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53745, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum329 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum329 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum329 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53746, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum330 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum330 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum330 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53747, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142596) =
      [(53745, 2), (53746, 2), (53747, 2)])

/-- Fully split scalar CSR row 142597, above 665051. -/
theorem row_142597 : ordinaryPi (FullData.A.row (142597 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 665051) := ⟨Elkies28.K28Z006.datum339.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142597 : Fin 149155) 665051
    Elkies28.K28Z006.datum339.translatedRoot Elkies28.K28Z006.datum340.translatedRoot Elkies28.K28Z006.datum341.translatedRoot
    Elkies28.K28Z006.datum339.exponent Elkies28.K28Z006.datum340.exponent Elkies28.K28Z006.datum341.exponent
    Elkies28.K28Z006.datum339.root Elkies28.K28Z006.datum340.root Elkies28.K28Z006.datum341.root
    53756 53757 53758
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum339 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum339 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum339 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53756, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum340 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum340 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum340 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53757, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum341 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum341 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum341 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53758, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142597) =
      [(53756, 2), (53757, 2), (53758, 2)])

/-- Fully split scalar CSR row 142598, above 665177. -/
theorem row_142598 : ordinaryPi (FullData.A.row (142598 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 665177) := ⟨Elkies28.K28Z006.datum348.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142598 : Fin 149155) 665177
    Elkies28.K28Z006.datum348.translatedRoot Elkies28.K28Z006.datum349.translatedRoot Elkies28.K28Z006.datum350.translatedRoot
    Elkies28.K28Z006.datum348.exponent Elkies28.K28Z006.datum349.exponent Elkies28.K28Z006.datum350.exponent
    Elkies28.K28Z006.datum348.root Elkies28.K28Z006.datum349.root Elkies28.K28Z006.datum350.root
    53765 53766 53767
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum348 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum348 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum348 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53765, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum349 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum349 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum349 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53766, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum350 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum350 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum350 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53767, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142598) =
      [(53765, 2), (53766, 2), (53767, 2)])

/-- Fully split scalar CSR row 142599, above 665179. -/
theorem row_142599 : ordinaryPi (FullData.A.row (142599 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 665179) := ⟨Elkies28.K28Z006.datum351.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142599 : Fin 149155) 665179
    Elkies28.K28Z006.datum351.translatedRoot Elkies28.K28Z006.datum352.translatedRoot Elkies28.K28Z006.datum353.translatedRoot
    Elkies28.K28Z006.datum351.exponent Elkies28.K28Z006.datum352.exponent Elkies28.K28Z006.datum353.exponent
    Elkies28.K28Z006.datum351.root Elkies28.K28Z006.datum352.root Elkies28.K28Z006.datum353.root
    53768 53769 53770
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum351 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum351 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum351 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53768, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum352 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum352 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum352 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53769, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum353 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum353 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum353 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53770, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142599) =
      [(53768, 2), (53769, 2), (53770, 2)])

/-- Fully split scalar CSR row 142600, above 665207. -/
theorem row_142600 : ordinaryPi (FullData.A.row (142600 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 665207) := ⟨Elkies28.K28Z006.datum355.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142600 : Fin 149155) 665207
    Elkies28.K28Z006.datum355.translatedRoot Elkies28.K28Z006.datum356.translatedRoot Elkies28.K28Z006.datum357.translatedRoot
    Elkies28.K28Z006.datum355.exponent Elkies28.K28Z006.datum356.exponent Elkies28.K28Z006.datum357.exponent
    Elkies28.K28Z006.datum355.root Elkies28.K28Z006.datum356.root Elkies28.K28Z006.datum357.root
    53772 53773 53774
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum355 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum355 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum355 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53772, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum356 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum356 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum356 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53773, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum357 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum357 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum357 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53774, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142600) =
      [(53772, 2), (53773, 2), (53774, 2)])

/-- Fully split scalar CSR row 142601, above 665303. -/
theorem row_142601 : ordinaryPi (FullData.A.row (142601 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 665303) := ⟨Elkies28.K28Z006.datum364.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142601 : Fin 149155) 665303
    Elkies28.K28Z006.datum364.translatedRoot Elkies28.K28Z006.datum365.translatedRoot Elkies28.K28Z006.datum366.translatedRoot
    Elkies28.K28Z006.datum364.exponent Elkies28.K28Z006.datum365.exponent Elkies28.K28Z006.datum366.exponent
    Elkies28.K28Z006.datum364.root Elkies28.K28Z006.datum365.root Elkies28.K28Z006.datum366.root
    53781 53782 53783
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum364 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum364 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum364 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53781, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum365 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum365 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum365 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53782, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum366 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum366 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum366 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53783, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142601) =
      [(53781, 2), (53782, 2), (53783, 2)])

/-- Fully split scalar CSR row 142602, above 665351. -/
theorem row_142602 : ordinaryPi (FullData.A.row (142602 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 665351) := ⟨Elkies28.K28Z006.datum368.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142602 : Fin 149155) 665351
    Elkies28.K28Z006.datum368.translatedRoot Elkies28.K28Z006.datum369.translatedRoot Elkies28.K28Z006.datum370.translatedRoot
    Elkies28.K28Z006.datum368.exponent Elkies28.K28Z006.datum369.exponent Elkies28.K28Z006.datum370.exponent
    Elkies28.K28Z006.datum368.root Elkies28.K28Z006.datum369.root Elkies28.K28Z006.datum370.root
    53785 53786 53787
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum368 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum368 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum368 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53785, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum369 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum369 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum369 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53786, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum370 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum370 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum370 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53787, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142602) =
      [(53785, 2), (53786, 2), (53787, 2)])

/-- Fully split scalar CSR row 142603, above 665381. -/
theorem row_142603 : ordinaryPi (FullData.A.row (142603 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 665381) := ⟨Elkies28.K28Z006.datum372.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142603 : Fin 149155) 665381
    Elkies28.K28Z006.datum372.translatedRoot Elkies28.K28Z006.datum373.translatedRoot Elkies28.K28Z006.datum374.translatedRoot
    Elkies28.K28Z006.datum372.exponent Elkies28.K28Z006.datum373.exponent Elkies28.K28Z006.datum374.exponent
    Elkies28.K28Z006.datum372.root Elkies28.K28Z006.datum373.root Elkies28.K28Z006.datum374.root
    53789 53790 53791
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum372 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum372 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum372 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53789, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum373 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum373 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum373 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53790, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum374 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum374 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum374 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53791, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142603) =
      [(53789, 2), (53790, 2), (53791, 2)])

/-- Fully split scalar CSR row 142604, above 665479. -/
theorem row_142604 : ordinaryPi (FullData.A.row (142604 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 665479) := ⟨Elkies28.K28Z006.datum378.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142604 : Fin 149155) 665479
    Elkies28.K28Z006.datum378.translatedRoot Elkies28.K28Z006.datum379.translatedRoot Elkies28.K28Z006.datum380.translatedRoot
    Elkies28.K28Z006.datum378.exponent Elkies28.K28Z006.datum379.exponent Elkies28.K28Z006.datum380.exponent
    Elkies28.K28Z006.datum378.root Elkies28.K28Z006.datum379.root Elkies28.K28Z006.datum380.root
    53795 53796 53797
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum378 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum378 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum378 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53795, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum379 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum379 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum379 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53796, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum380 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum380 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum380 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53797, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142604) =
      [(53795, 2), (53796, 2), (53797, 2)])

/-- Fully split scalar CSR row 142605, above 665527. -/
theorem row_142605 : ordinaryPi (FullData.A.row (142605 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 665527) := ⟨Elkies28.K28Z006.datum381.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142605 : Fin 149155) 665527
    Elkies28.K28Z006.datum381.translatedRoot Elkies28.K28Z006.datum382.translatedRoot Elkies28.K28Z006.datum383.translatedRoot
    Elkies28.K28Z006.datum381.exponent Elkies28.K28Z006.datum382.exponent Elkies28.K28Z006.datum383.exponent
    Elkies28.K28Z006.datum381.root Elkies28.K28Z006.datum382.root Elkies28.K28Z006.datum383.root
    53798 53799 53800
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum381 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum381 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum381 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53798, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum382 ∈ Elkies28.K28C268.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum382 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum382 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53799, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum383 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum383 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum383 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53800, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142605) =
      [(53798, 2), (53799, 2), (53800, 2)])

/-- Fully split scalar CSR row 142606, above 665659. -/
theorem row_142606 : ordinaryPi (FullData.A.row (142606 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 665659) := ⟨Elkies28.K28Z006.datum386.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142606 : Fin 149155) 665659
    Elkies28.K28Z006.datum386.translatedRoot Elkies28.K28Z006.datum387.translatedRoot Elkies28.K28Z006.datum388.translatedRoot
    Elkies28.K28Z006.datum386.exponent Elkies28.K28Z006.datum387.exponent Elkies28.K28Z006.datum388.exponent
    Elkies28.K28Z006.datum386.root Elkies28.K28Z006.datum387.root Elkies28.K28Z006.datum388.root
    53803 53804 53805
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum386 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum386 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum386 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53803, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum387 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum387 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum387 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53804, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum388 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum388 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum388 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53805, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142606) =
      [(53803, 2), (53804, 2), (53805, 2)])

/-- Fully split scalar CSR row 142607, above 665747. -/
theorem row_142607 : ordinaryPi (FullData.A.row (142607 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 665747) := ⟨Elkies28.K28Z006.datum392.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142607 : Fin 149155) 665747
    Elkies28.K28Z006.datum392.translatedRoot Elkies28.K28Z006.datum393.translatedRoot Elkies28.K28Z006.datum394.translatedRoot
    Elkies28.K28Z006.datum392.exponent Elkies28.K28Z006.datum393.exponent Elkies28.K28Z006.datum394.exponent
    Elkies28.K28Z006.datum392.root Elkies28.K28Z006.datum393.root Elkies28.K28Z006.datum394.root
    53809 53810 53811
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum392 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum392 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum392 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53809, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum393 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum393 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum393 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53810, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum394 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum394 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum394 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53811, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142607) =
      [(53809, 2), (53810, 2), (53811, 2)])

/-- Fully split scalar CSR row 142608, above 665857. -/
theorem row_142608 : ordinaryPi (FullData.A.row (142608 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 665857) := ⟨Elkies28.K28Z006.datum400.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142608 : Fin 149155) 665857
    Elkies28.K28Z006.datum400.translatedRoot Elkies28.K28Z006.datum401.translatedRoot Elkies28.K28Z006.datum402.translatedRoot
    Elkies28.K28Z006.datum400.exponent Elkies28.K28Z006.datum401.exponent Elkies28.K28Z006.datum402.exponent
    Elkies28.K28Z006.datum400.root Elkies28.K28Z006.datum401.root Elkies28.K28Z006.datum402.root
    53817 53818 53819
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum400 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum400 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum400 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum400 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum400 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53817, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum401 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum401 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum401 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum401 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum401 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53818, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum402 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum402 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum402 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum402 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum402 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53819, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142608) =
      [(53817, 2), (53818, 2), (53819, 2)])

/-- Fully split scalar CSR row 142609, above 665921. -/
theorem row_142609 : ordinaryPi (FullData.A.row (142609 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 665921) := ⟨Elkies28.K28Z006.datum403.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142609 : Fin 149155) 665921
    Elkies28.K28Z006.datum403.translatedRoot Elkies28.K28Z006.datum404.translatedRoot Elkies28.K28Z006.datum405.translatedRoot
    Elkies28.K28Z006.datum403.exponent Elkies28.K28Z006.datum404.exponent Elkies28.K28Z006.datum405.exponent
    Elkies28.K28Z006.datum403.root Elkies28.K28Z006.datum404.root Elkies28.K28Z006.datum405.root
    53820 53821 53822
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum403 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum403 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum403 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum403 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum403 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53820, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum404 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum404 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum404 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum404 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum404 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53821, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum405 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum405 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum405 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum405 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum405 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53822, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142609) =
      [(53820, 2), (53821, 2), (53822, 2)])

/-- Fully split scalar CSR row 142610, above 666023. -/
theorem row_142610 : ordinaryPi (FullData.A.row (142610 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 666023) := ⟨Elkies28.K28Z006.datum409.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142610 : Fin 149155) 666023
    Elkies28.K28Z006.datum409.translatedRoot Elkies28.K28Z006.datum410.translatedRoot Elkies28.K28Z006.datum411.translatedRoot
    Elkies28.K28Z006.datum409.exponent Elkies28.K28Z006.datum410.exponent Elkies28.K28Z006.datum411.exponent
    Elkies28.K28Z006.datum409.root Elkies28.K28Z006.datum410.root Elkies28.K28Z006.datum411.root
    53826 53827 53828
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum409 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum409 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum409 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum409 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum409 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53826, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum410 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum410 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum410 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum410 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum410 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53827, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum411 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum411 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum411 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum411 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum411 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53828, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142610) =
      [(53826, 2), (53827, 2), (53828, 2)])

/-- Fully split scalar CSR row 142611, above 666089. -/
theorem row_142611 : ordinaryPi (FullData.A.row (142611 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 666089) := ⟨Elkies28.K28Z006.datum416.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142611 : Fin 149155) 666089
    Elkies28.K28Z006.datum416.translatedRoot Elkies28.K28Z006.datum417.translatedRoot Elkies28.K28Z006.datum418.translatedRoot
    Elkies28.K28Z006.datum416.exponent Elkies28.K28Z006.datum417.exponent Elkies28.K28Z006.datum418.exponent
    Elkies28.K28Z006.datum416.root Elkies28.K28Z006.datum417.root Elkies28.K28Z006.datum418.root
    53833 53834 53835
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum416 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum416 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum416 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum416 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum416 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum417 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum417 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum417 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum417 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum417 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53834, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum418 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum418 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum418 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum418 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum418 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53835, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142611) =
      [(53833, 2), (53834, 2), (53835, 2)])

/-- Fully split scalar CSR row 142612, above 666109. -/
theorem row_142612 : ordinaryPi (FullData.A.row (142612 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 666109) := ⟨Elkies28.K28Z006.datum420.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142612 : Fin 149155) 666109
    Elkies28.K28Z006.datum420.translatedRoot Elkies28.K28Z006.datum421.translatedRoot Elkies28.K28Z006.datum422.translatedRoot
    Elkies28.K28Z006.datum420.exponent Elkies28.K28Z006.datum421.exponent Elkies28.K28Z006.datum422.exponent
    Elkies28.K28Z006.datum420.root Elkies28.K28Z006.datum421.root Elkies28.K28Z006.datum422.root
    53837 53838 53839
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum420 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum420 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum420 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum420 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum420 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53837, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum421 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum421 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum421 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum421 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum421 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53838, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum422 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum422 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum422 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum422 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum422 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53839, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142612) =
      [(53837, 2), (53838, 2), (53839, 2)])

/-- Fully split scalar CSR row 142613, above 666191. -/
theorem row_142613 : ordinaryPi (FullData.A.row (142613 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 666191) := ⟨Elkies28.K28Z006.datum426.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142613 : Fin 149155) 666191
    Elkies28.K28Z006.datum426.translatedRoot Elkies28.K28Z006.datum427.translatedRoot Elkies28.K28Z006.datum428.translatedRoot
    Elkies28.K28Z006.datum426.exponent Elkies28.K28Z006.datum427.exponent Elkies28.K28Z006.datum428.exponent
    Elkies28.K28Z006.datum426.root Elkies28.K28Z006.datum427.root Elkies28.K28Z006.datum428.root
    53843 53844 53845
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum426 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum426 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum426 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum426 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum426 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53843, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum427 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum427 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum427 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum427 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum427 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53844, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum428 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum428 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum428 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum428 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum428 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53845, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142613) =
      [(53843, 2), (53844, 2), (53845, 2)])

/-- Fully split scalar CSR row 142614, above 666277. -/
theorem row_142614 : ordinaryPi (FullData.A.row (142614 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 666277) := ⟨Elkies28.K28Z006.datum432.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142614 : Fin 149155) 666277
    Elkies28.K28Z006.datum432.translatedRoot Elkies28.K28Z006.datum433.translatedRoot Elkies28.K28Z006.datum434.translatedRoot
    Elkies28.K28Z006.datum432.exponent Elkies28.K28Z006.datum433.exponent Elkies28.K28Z006.datum434.exponent
    Elkies28.K28Z006.datum432.root Elkies28.K28Z006.datum433.root Elkies28.K28Z006.datum434.root
    53849 53850 53851
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum432 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum432 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum432 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum432 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum432 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum433 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum433 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum433 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum433 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum433 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53850, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum434 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum434 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum434 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum434 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum434 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53851, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142614) =
      [(53849, 2), (53850, 2), (53851, 2)])

/-- Fully split scalar CSR row 142615, above 666329. -/
theorem row_142615 : ordinaryPi (FullData.A.row (142615 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 666329) := ⟨Elkies28.K28Z006.datum436.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142615 : Fin 149155) 666329
    Elkies28.K28Z006.datum436.translatedRoot Elkies28.K28Z006.datum437.translatedRoot Elkies28.K28Z006.datum438.translatedRoot
    Elkies28.K28Z006.datum436.exponent Elkies28.K28Z006.datum437.exponent Elkies28.K28Z006.datum438.exponent
    Elkies28.K28Z006.datum436.root Elkies28.K28Z006.datum437.root Elkies28.K28Z006.datum438.root
    53853 53854 53855
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum436 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum436 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum436 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum436 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum436 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53853, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum437 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum437 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum437 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum437 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum437 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53854, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum438 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum438 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum438 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum438 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum438 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53855, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142615) =
      [(53853, 2), (53854, 2), (53855, 2)])

/-- Fully split scalar CSR row 142616, above 666461. -/
theorem row_142616 : ordinaryPi (FullData.A.row (142616 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 666461) := ⟨Elkies28.K28Z006.datum445.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142616 : Fin 149155) 666461
    Elkies28.K28Z006.datum445.translatedRoot Elkies28.K28Z006.datum446.translatedRoot Elkies28.K28Z006.datum447.translatedRoot
    Elkies28.K28Z006.datum445.exponent Elkies28.K28Z006.datum446.exponent Elkies28.K28Z006.datum447.exponent
    Elkies28.K28Z006.datum445.root Elkies28.K28Z006.datum446.root Elkies28.K28Z006.datum447.root
    53862 53863 53864
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum445 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum445 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum445 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum445 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum445 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53862, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum446 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum446 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum446 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum446 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum446 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53863, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum447 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum447 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum447 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum447 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum447 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53864, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142616) =
      [(53862, 2), (53863, 2), (53864, 2)])

/-- Fully split scalar CSR row 142617, above 666527. -/
theorem row_142617 : ordinaryPi (FullData.A.row (142617 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 666527) := ⟨Elkies28.K28Z006.datum450.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142617 : Fin 149155) 666527
    Elkies28.K28Z006.datum450.translatedRoot Elkies28.K28Z006.datum451.translatedRoot Elkies28.K28Z006.datum452.translatedRoot
    Elkies28.K28Z006.datum450.exponent Elkies28.K28Z006.datum451.exponent Elkies28.K28Z006.datum452.exponent
    Elkies28.K28Z006.datum450.root Elkies28.K28Z006.datum451.root Elkies28.K28Z006.datum452.root
    53867 53868 53869
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum450 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum450 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum450 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum450 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum450 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53867, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum451 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum451 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum451 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum451 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum451 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53868, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum452 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum452 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum452 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum452 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum452 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53869, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142617) =
      [(53867, 2), (53868, 2), (53869, 2)])

/-- Fully split scalar CSR row 142618, above 666599. -/
theorem row_142618 : ordinaryPi (FullData.A.row (142618 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 666599) := ⟨Elkies28.K28Z006.datum456.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142618 : Fin 149155) 666599
    Elkies28.K28Z006.datum456.translatedRoot Elkies28.K28Z006.datum457.translatedRoot Elkies28.K28Z006.datum458.translatedRoot
    Elkies28.K28Z006.datum456.exponent Elkies28.K28Z006.datum457.exponent Elkies28.K28Z006.datum458.exponent
    Elkies28.K28Z006.datum456.root Elkies28.K28Z006.datum457.root Elkies28.K28Z006.datum458.root
    53873 53874 53875
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum456 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum456 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum456 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum456 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum456 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53873, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum457 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum457 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum457 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum457 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum457 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53874, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum458 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum458 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum458 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum458 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum458 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53875, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142618) =
      [(53873, 2), (53874, 2), (53875, 2)])

/-- Fully split scalar CSR row 142619, above 666607. -/
theorem row_142619 : ordinaryPi (FullData.A.row (142619 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 666607) := ⟨Elkies28.K28Z006.datum459.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142619 : Fin 149155) 666607
    Elkies28.K28Z006.datum459.translatedRoot Elkies28.K28Z006.datum460.translatedRoot Elkies28.K28Z006.datum461.translatedRoot
    Elkies28.K28Z006.datum459.exponent Elkies28.K28Z006.datum460.exponent Elkies28.K28Z006.datum461.exponent
    Elkies28.K28Z006.datum459.root Elkies28.K28Z006.datum460.root Elkies28.K28Z006.datum461.root
    53876 53877 53878
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum459 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum459 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum459 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum459 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum459 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53876, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum460 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum460 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum460 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum460 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum460 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53877, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum461 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum461 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum461 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum461 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum461 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53878, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142619) =
      [(53876, 2), (53877, 2), (53878, 2)])

/-- Fully split scalar CSR row 142620, above 666733. -/
theorem row_142620 : ordinaryPi (FullData.A.row (142620 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 666733) := ⟨Elkies28.K28Z006.datum470.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142620 : Fin 149155) 666733
    Elkies28.K28Z006.datum470.translatedRoot Elkies28.K28Z006.datum471.translatedRoot Elkies28.K28Z006.datum472.translatedRoot
    Elkies28.K28Z006.datum470.exponent Elkies28.K28Z006.datum471.exponent Elkies28.K28Z006.datum472.exponent
    Elkies28.K28Z006.datum470.root Elkies28.K28Z006.datum471.root Elkies28.K28Z006.datum472.root
    53887 53888 53889
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum470 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum470 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum470 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum470 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum470 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53887, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum471 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum471 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum471 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum471 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum471 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53888, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum472 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum472 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum472 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum472 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum472 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53889, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142620) =
      [(53887, 2), (53888, 2), (53889, 2)])

/-- Fully split scalar CSR row 142621, above 666737. -/
theorem row_142621 : ordinaryPi (FullData.A.row (142621 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 666737) := ⟨Elkies28.K28Z006.datum473.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142621 : Fin 149155) 666737
    Elkies28.K28Z006.datum473.translatedRoot Elkies28.K28Z006.datum474.translatedRoot Elkies28.K28Z006.datum475.translatedRoot
    Elkies28.K28Z006.datum473.exponent Elkies28.K28Z006.datum474.exponent Elkies28.K28Z006.datum475.exponent
    Elkies28.K28Z006.datum473.root Elkies28.K28Z006.datum474.root Elkies28.K28Z006.datum475.root
    53890 53891 53892
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum473 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum473 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum473 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum473 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum473 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53890, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum474 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum474 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum474 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum474 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum474 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53891, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum475 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum475 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum475 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum475 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum475 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53892, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142621) =
      [(53890, 2), (53891, 2), (53892, 2)])

/-- Fully split scalar CSR row 142622, above 667013. -/
theorem row_142622 : ordinaryPi (FullData.A.row (142622 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 667013) := ⟨Elkies28.K28Z006.datum485.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142622 : Fin 149155) 667013
    Elkies28.K28Z006.datum485.translatedRoot Elkies28.K28Z006.datum486.translatedRoot Elkies28.K28Z006.datum487.translatedRoot
    Elkies28.K28Z006.datum485.exponent Elkies28.K28Z006.datum486.exponent Elkies28.K28Z006.datum487.exponent
    Elkies28.K28Z006.datum485.root Elkies28.K28Z006.datum486.root Elkies28.K28Z006.datum487.root
    53902 53903 53904
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum485 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum485 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum485 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum485 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum485 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53902, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum486 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum486 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum486 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum486 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum486 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53903, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum487 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum487 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum487 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum487 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum487 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53904, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142622) =
      [(53902, 2), (53903, 2), (53904, 2)])

/-- Fully split scalar CSR row 142623, above 667021. -/
theorem row_142623 : ordinaryPi (FullData.A.row (142623 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 667021) := ⟨Elkies28.K28Z006.datum488.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142623 : Fin 149155) 667021
    Elkies28.K28Z006.datum488.translatedRoot Elkies28.K28Z006.datum489.translatedRoot Elkies28.K28Z006.datum490.translatedRoot
    Elkies28.K28Z006.datum488.exponent Elkies28.K28Z006.datum489.exponent Elkies28.K28Z006.datum490.exponent
    Elkies28.K28Z006.datum488.root Elkies28.K28Z006.datum489.root Elkies28.K28Z006.datum490.root
    53905 53906 53907
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum488 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum488 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum488 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum488 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum488 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53905, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum489 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum489 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum489 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum489 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum489 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53906, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum490 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum490 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum490 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum490 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum490 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53907, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142623) =
      [(53905, 2), (53906, 2), (53907, 2)])

/-- Fully split scalar CSR row 142624, above 667123. -/
theorem row_142624 : ordinaryPi (FullData.A.row (142624 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 667123) := ⟨Elkies28.K28Z006.datum493.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142624 : Fin 149155) 667123
    Elkies28.K28Z006.datum493.translatedRoot Elkies28.K28Z006.datum494.translatedRoot Elkies28.K28Z006.datum495.translatedRoot
    Elkies28.K28Z006.datum493.exponent Elkies28.K28Z006.datum494.exponent Elkies28.K28Z006.datum495.exponent
    Elkies28.K28Z006.datum493.root Elkies28.K28Z006.datum494.root Elkies28.K28Z006.datum495.root
    53910 53911 53912
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum493 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum493 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum493 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum493 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum493 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53910, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum494 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum494 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum494 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum494 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum494 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53911, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum495 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum495 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum495 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum495 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum495 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53912, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142624) =
      [(53910, 2), (53911, 2), (53912, 2)])

/-- Fully split scalar CSR row 142625, above 667129. -/
theorem row_142625 : ordinaryPi (FullData.A.row (142625 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 667129) := ⟨Elkies28.K28Z006.datum497.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142625 : Fin 149155) 667129
    Elkies28.K28Z006.datum497.translatedRoot Elkies28.K28Z006.datum498.translatedRoot Elkies28.K28Z006.datum499.translatedRoot
    Elkies28.K28Z006.datum497.exponent Elkies28.K28Z006.datum498.exponent Elkies28.K28Z006.datum499.exponent
    Elkies28.K28Z006.datum497.root Elkies28.K28Z006.datum498.root Elkies28.K28Z006.datum499.root
    53914 53915 53916
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum497 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum497 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum497 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum497 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum497 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53914, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum498 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum498 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum498 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum498 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum498 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53915, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum499 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum499 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum499 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum499 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum499 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53916, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142625) =
      [(53914, 2), (53915, 2), (53916, 2)])

/-- Fully split scalar CSR row 142626, above 667141. -/
theorem row_142626 : ordinaryPi (FullData.A.row (142626 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 667141) := ⟨Elkies28.K28Z006.datum500.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142626 : Fin 149155) 667141
    Elkies28.K28Z006.datum500.translatedRoot Elkies28.K28Z006.datum501.translatedRoot Elkies28.K28Z006.datum502.translatedRoot
    Elkies28.K28Z006.datum500.exponent Elkies28.K28Z006.datum501.exponent Elkies28.K28Z006.datum502.exponent
    Elkies28.K28Z006.datum500.root Elkies28.K28Z006.datum501.root Elkies28.K28Z006.datum502.root
    53917 53918 53919
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum500 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum500 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum500 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum500 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum500 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53917, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum501 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum501 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum501 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum501 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum501 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53918, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum502 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum502 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum502 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum502 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum502 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53919, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142626) =
      [(53917, 2), (53918, 2), (53919, 2)])

/-- Fully split scalar CSR row 142627, above 667363. -/
theorem row_142627 : ordinaryPi (FullData.A.row (142627 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 667363) := ⟨Elkies28.K28Z006.datum513.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142627 : Fin 149155) 667363
    Elkies28.K28Z006.datum513.translatedRoot Elkies28.K28Z006.datum514.translatedRoot Elkies28.K28Z006.datum515.translatedRoot
    Elkies28.K28Z006.datum513.exponent Elkies28.K28Z006.datum514.exponent Elkies28.K28Z006.datum515.exponent
    Elkies28.K28Z006.datum513.root Elkies28.K28Z006.datum514.root Elkies28.K28Z006.datum515.root
    53930 53931 53932
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum513 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum513 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum513 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum513 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum513 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53930, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum514 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum514 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum514 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum514 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum514 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53931, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum515 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum515 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum515 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum515 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum515 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53932, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142627) =
      [(53930, 2), (53931, 2), (53932, 2)])

/-- Fully split scalar CSR row 142628, above 667427. -/
theorem row_142628 : ordinaryPi (FullData.A.row (142628 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 667427) := ⟨Elkies28.K28Z006.datum521.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142628 : Fin 149155) 667427
    Elkies28.K28Z006.datum521.translatedRoot Elkies28.K28Z006.datum522.translatedRoot Elkies28.K28Z006.datum523.translatedRoot
    Elkies28.K28Z006.datum521.exponent Elkies28.K28Z006.datum522.exponent Elkies28.K28Z006.datum523.exponent
    Elkies28.K28Z006.datum521.root Elkies28.K28Z006.datum522.root Elkies28.K28Z006.datum523.root
    53938 53939 53940
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum521 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum521 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum521 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum521 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum521 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53938, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum522 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum522 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum522 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum522 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum522 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53939, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum523 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum523 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum523 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum523 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum523 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53940, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142628) =
      [(53938, 2), (53939, 2), (53940, 2)])

/-- Fully split scalar CSR row 142629, above 667501. -/
theorem row_142629 : ordinaryPi (FullData.A.row (142629 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 667501) := ⟨Elkies28.K28Z006.datum527.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142629 : Fin 149155) 667501
    Elkies28.K28Z006.datum527.translatedRoot Elkies28.K28Z006.datum528.translatedRoot Elkies28.K28Z006.datum529.translatedRoot
    Elkies28.K28Z006.datum527.exponent Elkies28.K28Z006.datum528.exponent Elkies28.K28Z006.datum529.exponent
    Elkies28.K28Z006.datum527.root Elkies28.K28Z006.datum528.root Elkies28.K28Z006.datum529.root
    53944 53945 53946
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum527 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum527 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum527 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum527 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum527 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53944, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum528 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum528 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum528 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum528 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum528 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53945, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum529 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum529 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum529 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum529 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum529 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53946, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142629) =
      [(53944, 2), (53945, 2), (53946, 2)])

/-- Fully split scalar CSR row 142630, above 667559. -/
theorem row_142630 : ordinaryPi (FullData.A.row (142630 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 667559) := ⟨Elkies28.K28Z006.datum535.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142630 : Fin 149155) 667559
    Elkies28.K28Z006.datum535.translatedRoot Elkies28.K28Z006.datum536.translatedRoot Elkies28.K28Z006.datum537.translatedRoot
    Elkies28.K28Z006.datum535.exponent Elkies28.K28Z006.datum536.exponent Elkies28.K28Z006.datum537.exponent
    Elkies28.K28Z006.datum535.root Elkies28.K28Z006.datum536.root Elkies28.K28Z006.datum537.root
    53952 53953 53954
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum535 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum535 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum535 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum535 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum535 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53952, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum536 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum536 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum536 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum536 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum536 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53953, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum537 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum537 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum537 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum537 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum537 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53954, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142630) =
      [(53952, 2), (53953, 2), (53954, 2)])

/-- Fully split scalar CSR row 142631, above 667649. -/
theorem row_142631 : ordinaryPi (FullData.A.row (142631 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 667649) := ⟨Elkies28.K28Z006.datum541.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142631 : Fin 149155) 667649
    Elkies28.K28Z006.datum541.translatedRoot Elkies28.K28Z006.datum542.translatedRoot Elkies28.K28Z006.datum543.translatedRoot
    Elkies28.K28Z006.datum541.exponent Elkies28.K28Z006.datum542.exponent Elkies28.K28Z006.datum543.exponent
    Elkies28.K28Z006.datum541.root Elkies28.K28Z006.datum542.root Elkies28.K28Z006.datum543.root
    53958 53959 53960
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum541 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum541 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum541 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum541 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum541 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53958, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum542 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum542 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum542 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum542 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum542 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53959, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum543 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum543 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum543 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum543 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum543 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53960, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142631) =
      [(53958, 2), (53959, 2), (53960, 2)])

/-- Fully split scalar CSR row 142632, above 667673. -/
theorem row_142632 : ordinaryPi (FullData.A.row (142632 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 667673) := ⟨Elkies28.K28Z006.datum545.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142632 : Fin 149155) 667673
    Elkies28.K28Z006.datum545.translatedRoot Elkies28.K28Z006.datum546.translatedRoot Elkies28.K28Z006.datum547.translatedRoot
    Elkies28.K28Z006.datum545.exponent Elkies28.K28Z006.datum546.exponent Elkies28.K28Z006.datum547.exponent
    Elkies28.K28Z006.datum545.root Elkies28.K28Z006.datum546.root Elkies28.K28Z006.datum547.root
    53962 53963 53964
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum545 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum545 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum545 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum545 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum545 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53962, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum546 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum546 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum546 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum546 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum546 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53963, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum547 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum547 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum547 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum547 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum547 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53964, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142632) =
      [(53962, 2), (53963, 2), (53964, 2)])

/-- Fully split scalar CSR row 142633, above 667687. -/
theorem row_142633 : ordinaryPi (FullData.A.row (142633 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 667687) := ⟨Elkies28.K28Z006.datum548.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142633 : Fin 149155) 667687
    Elkies28.K28Z006.datum548.translatedRoot Elkies28.K28Z006.datum549.translatedRoot Elkies28.K28Z006.datum550.translatedRoot
    Elkies28.K28Z006.datum548.exponent Elkies28.K28Z006.datum549.exponent Elkies28.K28Z006.datum550.exponent
    Elkies28.K28Z006.datum548.root Elkies28.K28Z006.datum549.root Elkies28.K28Z006.datum550.root
    53965 53966 53967
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum548 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum548 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum548 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum548 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum548 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53965, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum549 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum549 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum549 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum549 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum549 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53966, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum550 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum550 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum550 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum550 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum550 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53967, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142633) =
      [(53965, 2), (53966, 2), (53967, 2)])

/-- Fully split scalar CSR row 142634, above 667753. -/
theorem row_142634 : ordinaryPi (FullData.A.row (142634 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 667753) := ⟨Elkies28.K28Z006.datum553.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142634 : Fin 149155) 667753
    Elkies28.K28Z006.datum553.translatedRoot Elkies28.K28Z006.datum554.translatedRoot Elkies28.K28Z006.datum555.translatedRoot
    Elkies28.K28Z006.datum553.exponent Elkies28.K28Z006.datum554.exponent Elkies28.K28Z006.datum555.exponent
    Elkies28.K28Z006.datum553.root Elkies28.K28Z006.datum554.root Elkies28.K28Z006.datum555.root
    53970 53971 53972
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum553 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum553 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum553 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum553 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum553 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53970, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum554 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum554 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum554 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum554 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum554 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53971, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum555 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum555 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum555 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum555 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum555 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53972, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142634) =
      [(53970, 2), (53971, 2), (53972, 2)])

/-- Fully split scalar CSR row 142635, above 668009. -/
theorem row_142635 : ordinaryPi (FullData.A.row (142635 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 668009) := ⟨Elkies28.K28Z006.datum564.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142635 : Fin 149155) 668009
    Elkies28.K28Z006.datum564.translatedRoot Elkies28.K28Z006.datum565.translatedRoot Elkies28.K28Z006.datum566.translatedRoot
    Elkies28.K28Z006.datum564.exponent Elkies28.K28Z006.datum565.exponent Elkies28.K28Z006.datum566.exponent
    Elkies28.K28Z006.datum564.root Elkies28.K28Z006.datum565.root Elkies28.K28Z006.datum566.root
    53981 53982 53983
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum564 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum564 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum564 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum564 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum564 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53981, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum565 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum565 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum565 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum565 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum565 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53982, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum566 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum566 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum566 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum566 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum566 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53983, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142635) =
      [(53981, 2), (53982, 2), (53983, 2)])

/-- Fully split scalar CSR row 142636, above 668047. -/
theorem row_142636 : ordinaryPi (FullData.A.row (142636 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 668047) := ⟨Elkies28.K28Z006.datum568.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142636 : Fin 149155) 668047
    Elkies28.K28Z006.datum568.translatedRoot Elkies28.K28Z006.datum569.translatedRoot Elkies28.K28Z006.datum570.translatedRoot
    Elkies28.K28Z006.datum568.exponent Elkies28.K28Z006.datum569.exponent Elkies28.K28Z006.datum570.exponent
    Elkies28.K28Z006.datum568.root Elkies28.K28Z006.datum569.root Elkies28.K28Z006.datum570.root
    53985 53986 53987
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum568 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum568 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum568 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum568 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum568 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53985, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum569 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum569 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum569 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum569 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum569 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53986, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum570 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum570 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum570 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum570 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum570 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53987, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142636) =
      [(53985, 2), (53986, 2), (53987, 2)])

/-- Fully split scalar CSR row 142637, above 668153. -/
theorem row_142637 : ordinaryPi (FullData.A.row (142637 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 668153) := ⟨Elkies28.K28Z006.datum575.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142637 : Fin 149155) 668153
    Elkies28.K28Z006.datum575.translatedRoot Elkies28.K28Z006.datum576.translatedRoot Elkies28.K28Z006.datum577.translatedRoot
    Elkies28.K28Z006.datum575.exponent Elkies28.K28Z006.datum576.exponent Elkies28.K28Z006.datum577.exponent
    Elkies28.K28Z006.datum575.root Elkies28.K28Z006.datum576.root Elkies28.K28Z006.datum577.root
    53992 53993 53994
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum575 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum575 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum575 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum575 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum575 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53992, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum576 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum576 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum576 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum576 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum576 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53993, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum577 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum577 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum577 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum577 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum577 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53994, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142637) =
      [(53992, 2), (53993, 2), (53994, 2)])

/-- Fully split scalar CSR row 142638, above 668159. -/
theorem row_142638 : ordinaryPi (FullData.A.row (142638 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 668159) := ⟨Elkies28.K28Z006.datum578.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142638 : Fin 149155) 668159
    Elkies28.K28Z006.datum578.translatedRoot Elkies28.K28Z006.datum579.translatedRoot Elkies28.K28Z006.datum580.translatedRoot
    Elkies28.K28Z006.datum578.exponent Elkies28.K28Z006.datum579.exponent Elkies28.K28Z006.datum580.exponent
    Elkies28.K28Z006.datum578.root Elkies28.K28Z006.datum579.root Elkies28.K28Z006.datum580.root
    53995 53996 53997
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum578 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum578 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum578 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum578 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum578 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53995, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum579 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum579 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum579 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum579 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum579 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53996, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum580 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum580 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum580 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum580 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum580 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53997, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142638) =
      [(53995, 2), (53996, 2), (53997, 2)])

/-- Fully split scalar CSR row 142639, above 668209. -/
theorem row_142639 : ordinaryPi (FullData.A.row (142639 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 668209) := ⟨Elkies28.K28Z006.datum581.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142639 : Fin 149155) 668209
    Elkies28.K28Z006.datum581.translatedRoot Elkies28.K28Z006.datum582.translatedRoot Elkies28.K28Z006.datum583.translatedRoot
    Elkies28.K28Z006.datum581.exponent Elkies28.K28Z006.datum582.exponent Elkies28.K28Z006.datum583.exponent
    Elkies28.K28Z006.datum581.root Elkies28.K28Z006.datum582.root Elkies28.K28Z006.datum583.root
    53998 53999 54000
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum581 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum581 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum581 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum581 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum581 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53998, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum582 ∈ Elkies28.K28C269.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum582 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum582 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum582 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum582 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53999, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum583 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum583 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum583 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum583 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum583 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54000, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142639) =
      [(53998, 2), (53999, 2), (54000, 2)])

/-- Fully split scalar CSR row 142640, above 668509. -/
theorem row_142640 : ordinaryPi (FullData.A.row (142640 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 668509) := ⟨Elkies28.K28Z006.datum587.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142640 : Fin 149155) 668509
    Elkies28.K28Z006.datum587.translatedRoot Elkies28.K28Z006.datum588.translatedRoot Elkies28.K28Z006.datum589.translatedRoot
    Elkies28.K28Z006.datum587.exponent Elkies28.K28Z006.datum588.exponent Elkies28.K28Z006.datum589.exponent
    Elkies28.K28Z006.datum587.root Elkies28.K28Z006.datum588.root Elkies28.K28Z006.datum589.root
    54004 54005 54006
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum587 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum587 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum587 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum587 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum587 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54004, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum588 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum588 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum588 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum588 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum588 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54005, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum589 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum589 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum589 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum589 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum589 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54006, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142640) =
      [(54004, 2), (54005, 2), (54006, 2)])

/-- Fully split scalar CSR row 142641, above 668543. -/
theorem row_142641 : ordinaryPi (FullData.A.row (142641 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 668543) := ⟨Elkies28.K28Z006.datum590.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142641 : Fin 149155) 668543
    Elkies28.K28Z006.datum590.translatedRoot Elkies28.K28Z006.datum591.translatedRoot Elkies28.K28Z006.datum592.translatedRoot
    Elkies28.K28Z006.datum590.exponent Elkies28.K28Z006.datum591.exponent Elkies28.K28Z006.datum592.exponent
    Elkies28.K28Z006.datum590.root Elkies28.K28Z006.datum591.root Elkies28.K28Z006.datum592.root
    54007 54008 54009
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum590 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum590 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum590 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum590 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum590 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54007, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum591 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum591 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum591 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum591 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum591 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54008, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum592 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum592 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum592 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum592 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum592 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54009, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142641) =
      [(54007, 2), (54008, 2), (54009, 2)])

/-- Fully split scalar CSR row 142642, above 668599. -/
theorem row_142642 : ordinaryPi (FullData.A.row (142642 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 668599) := ⟨Elkies28.K28Z006.datum595.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142642 : Fin 149155) 668599
    Elkies28.K28Z006.datum595.translatedRoot Elkies28.K28Z006.datum596.translatedRoot Elkies28.K28Z006.datum597.translatedRoot
    Elkies28.K28Z006.datum595.exponent Elkies28.K28Z006.datum596.exponent Elkies28.K28Z006.datum597.exponent
    Elkies28.K28Z006.datum595.root Elkies28.K28Z006.datum596.root Elkies28.K28Z006.datum597.root
    54012 54013 54014
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum595 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum595 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum595 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum595 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum595 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54012, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum596 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum596 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum596 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum596 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum596 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54013, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum597 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum597 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum597 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum597 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum597 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54014, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142642) =
      [(54012, 2), (54013, 2), (54014, 2)])

/-- Fully split scalar CSR row 142643, above 668687. -/
theorem row_142643 : ordinaryPi (FullData.A.row (142643 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 668687) := ⟨Elkies28.K28Z006.datum601.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142643 : Fin 149155) 668687
    Elkies28.K28Z006.datum601.translatedRoot Elkies28.K28Z006.datum602.translatedRoot Elkies28.K28Z006.datum603.translatedRoot
    Elkies28.K28Z006.datum601.exponent Elkies28.K28Z006.datum602.exponent Elkies28.K28Z006.datum603.exponent
    Elkies28.K28Z006.datum601.root Elkies28.K28Z006.datum602.root Elkies28.K28Z006.datum603.root
    54018 54019 54020
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum601 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum601 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum601 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum601 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum601 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54018, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum602 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum602 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum602 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum602 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum602 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54019, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum603 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum603 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum603 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum603 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum603 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54020, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142643) =
      [(54018, 2), (54019, 2), (54020, 2)])

/-- Fully split scalar CSR row 142644, above 668869. -/
theorem row_142644 : ordinaryPi (FullData.A.row (142644 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 668869) := ⟨Elkies28.K28Z006.datum615.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142644 : Fin 149155) 668869
    Elkies28.K28Z006.datum615.translatedRoot Elkies28.K28Z006.datum616.translatedRoot Elkies28.K28Z006.datum617.translatedRoot
    Elkies28.K28Z006.datum615.exponent Elkies28.K28Z006.datum616.exponent Elkies28.K28Z006.datum617.exponent
    Elkies28.K28Z006.datum615.root Elkies28.K28Z006.datum616.root Elkies28.K28Z006.datum617.root
    54032 54033 54034
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum615 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum615 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum615 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum615 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum615 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54032, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum616 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum616 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum616 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum616 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum616 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum617 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum617 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum617 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum617 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum617 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54034, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142644) =
      [(54032, 2), (54033, 2), (54034, 2)])

/-- Fully split scalar CSR row 142645, above 668963. -/
theorem row_142645 : ordinaryPi (FullData.A.row (142645 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 668963) := ⟨Elkies28.K28Z006.datum622.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142645 : Fin 149155) 668963
    Elkies28.K28Z006.datum622.translatedRoot Elkies28.K28Z006.datum623.translatedRoot Elkies28.K28Z006.datum624.translatedRoot
    Elkies28.K28Z006.datum622.exponent Elkies28.K28Z006.datum623.exponent Elkies28.K28Z006.datum624.exponent
    Elkies28.K28Z006.datum622.root Elkies28.K28Z006.datum623.root Elkies28.K28Z006.datum624.root
    54039 54040 54041
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum622 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum622 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum622 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum622 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum622 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54039, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum623 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum623 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum623 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum623 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum623 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54040, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum624 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum624 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum624 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum624 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum624 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54041, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142645) =
      [(54039, 2), (54040, 2), (54041, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
