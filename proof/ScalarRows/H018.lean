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
/-- Fully split scalar CSR row 135446, above 115321. -/
theorem row_135446 : ordinaryPi (FullData.A.row (135446 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 115321) := ⟨Elkies28.K28R054.datum059.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135446 : Fin 149155) 115321
    Elkies28.K28R054.datum059.translatedRoot Elkies28.K28R054.datum060.translatedRoot Elkies28.K28R054.datum061.translatedRoot
    Elkies28.K28R054.datum059.exponent Elkies28.K28R054.datum060.exponent Elkies28.K28R054.datum061.exponent
    Elkies28.K28R054.datum059.root Elkies28.K28R054.datum060.root Elkies28.K28R054.datum061.root
    10876 10877 10878
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum059 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum059 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum059 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10876, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum060 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum060 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum060 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10877, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum061 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum061 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum061 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10878, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135446) =
      [(10876, 2), (10877, 2), (10878, 2)])

/-- Fully split scalar CSR row 135447, above 115459. -/
theorem row_135447 : ordinaryPi (FullData.A.row (135447 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 115459) := ⟨Elkies28.K28R054.datum068.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135447 : Fin 149155) 115459
    Elkies28.K28R054.datum068.translatedRoot Elkies28.K28R054.datum069.translatedRoot Elkies28.K28R054.datum070.translatedRoot
    Elkies28.K28R054.datum068.exponent Elkies28.K28R054.datum069.exponent Elkies28.K28R054.datum070.exponent
    Elkies28.K28R054.datum068.root Elkies28.K28R054.datum069.root Elkies28.K28R054.datum070.root
    10885 10886 10887
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum068 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum068 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum068 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10885, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum069 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum069 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum069 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10886, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum070 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum070 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum070 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10887, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135447) =
      [(10885, 2), (10886, 2), (10887, 2)])

/-- Fully split scalar CSR row 135448, above 115471. -/
theorem row_135448 : ordinaryPi (FullData.A.row (135448 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 115471) := ⟨Elkies28.K28R054.datum071.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135448 : Fin 149155) 115471
    Elkies28.K28R054.datum071.translatedRoot Elkies28.K28R054.datum072.translatedRoot Elkies28.K28R054.datum073.translatedRoot
    Elkies28.K28R054.datum071.exponent Elkies28.K28R054.datum072.exponent Elkies28.K28R054.datum073.exponent
    Elkies28.K28R054.datum071.root Elkies28.K28R054.datum072.root Elkies28.K28R054.datum073.root
    10888 10889 10890
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum071 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum071 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum071 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10888, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum072 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum072 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum072 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10889, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum073 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum073 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum073 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10890, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135448) =
      [(10888, 2), (10889, 2), (10890, 2)])

/-- Fully split scalar CSR row 135449, above 115547. -/
theorem row_135449 : ordinaryPi (FullData.A.row (135449 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 115547) := ⟨Elkies28.K28R054.datum076.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135449 : Fin 149155) 115547
    Elkies28.K28R054.datum076.translatedRoot Elkies28.K28R054.datum077.translatedRoot Elkies28.K28R054.datum078.translatedRoot
    Elkies28.K28R054.datum076.exponent Elkies28.K28R054.datum077.exponent Elkies28.K28R054.datum078.exponent
    Elkies28.K28R054.datum076.root Elkies28.K28R054.datum077.root Elkies28.K28R054.datum078.root
    10893 10894 10895
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum076 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum076 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum076 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10893, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum077 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum077 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum077 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10894, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum078 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum078 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum078 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10895, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135449) =
      [(10893, 2), (10894, 2), (10895, 2)])

/-- Fully split scalar CSR row 135450, above 115561. -/
theorem row_135450 : ordinaryPi (FullData.A.row (135450 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 115561) := ⟨Elkies28.K28R054.datum079.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135450 : Fin 149155) 115561
    Elkies28.K28R054.datum079.translatedRoot Elkies28.K28R054.datum080.translatedRoot Elkies28.K28R054.datum081.translatedRoot
    Elkies28.K28R054.datum079.exponent Elkies28.K28R054.datum080.exponent Elkies28.K28R054.datum081.exponent
    Elkies28.K28R054.datum079.root Elkies28.K28R054.datum080.root Elkies28.K28R054.datum081.root
    10896 10897 10898
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum079 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum079 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum079 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10896, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum080 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum080 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum080 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10897, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum081 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum081 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum081 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10898, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135450) =
      [(10896, 2), (10897, 2), (10898, 2)])

/-- Fully split scalar CSR row 135451, above 115589. -/
theorem row_135451 : ordinaryPi (FullData.A.row (135451 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 115589) := ⟨Elkies28.K28R054.datum082.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135451 : Fin 149155) 115589
    Elkies28.K28R054.datum082.translatedRoot Elkies28.K28R054.datum083.translatedRoot Elkies28.K28R054.datum084.translatedRoot
    Elkies28.K28R054.datum082.exponent Elkies28.K28R054.datum083.exponent Elkies28.K28R054.datum084.exponent
    Elkies28.K28R054.datum082.root Elkies28.K28R054.datum083.root Elkies28.K28R054.datum084.root
    10899 10900 10901
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum082 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum082 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum082 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10899, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum083 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum083 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum083 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10900, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum084 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum084 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum084 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10901, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135451) =
      [(10899, 2), (10900, 2), (10901, 2)])

/-- Fully split scalar CSR row 135452, above 115601. -/
theorem row_135452 : ordinaryPi (FullData.A.row (135452 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 115601) := ⟨Elkies28.K28R054.datum086.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135452 : Fin 149155) 115601
    Elkies28.K28R054.datum086.translatedRoot Elkies28.K28R054.datum087.translatedRoot Elkies28.K28R054.datum088.translatedRoot
    Elkies28.K28R054.datum086.exponent Elkies28.K28R054.datum087.exponent Elkies28.K28R054.datum088.exponent
    Elkies28.K28R054.datum086.root Elkies28.K28R054.datum087.root Elkies28.K28R054.datum088.root
    10903 10904 10905
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum086 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum086 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum086 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10903, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum087 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum087 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum087 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10904, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum088 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum088 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum088 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10905, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135452) =
      [(10903, 2), (10904, 2), (10905, 2)])

/-- Fully split scalar CSR row 135453, above 115613. -/
theorem row_135453 : ordinaryPi (FullData.A.row (135453 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 115613) := ⟨Elkies28.K28R054.datum090.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135453 : Fin 149155) 115613
    Elkies28.K28R054.datum090.translatedRoot Elkies28.K28R054.datum091.translatedRoot Elkies28.K28R054.datum092.translatedRoot
    Elkies28.K28R054.datum090.exponent Elkies28.K28R054.datum091.exponent Elkies28.K28R054.datum092.exponent
    Elkies28.K28R054.datum090.root Elkies28.K28R054.datum091.root Elkies28.K28R054.datum092.root
    10907 10908 10909
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum090 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum090 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum090 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10907, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum091 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum091 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum091 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10908, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum092 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum092 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum092 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10909, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135453) =
      [(10907, 2), (10908, 2), (10909, 2)])

/-- Fully split scalar CSR row 135454, above 115733. -/
theorem row_135454 : ordinaryPi (FullData.A.row (135454 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 115733) := ⟨Elkies28.K28R054.datum097.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135454 : Fin 149155) 115733
    Elkies28.K28R054.datum097.translatedRoot Elkies28.K28R054.datum098.translatedRoot Elkies28.K28R054.datum099.translatedRoot
    Elkies28.K28R054.datum097.exponent Elkies28.K28R054.datum098.exponent Elkies28.K28R054.datum099.exponent
    Elkies28.K28R054.datum097.root Elkies28.K28R054.datum098.root Elkies28.K28R054.datum099.root
    10914 10915 10916
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum097 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum097 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum097 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10914, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum098 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum098 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum098 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10915, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum099 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum099 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum099 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10916, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135454) =
      [(10914, 2), (10915, 2), (10916, 2)])

/-- Fully split scalar CSR row 135455, above 115751. -/
theorem row_135455 : ordinaryPi (FullData.A.row (135455 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 115751) := ⟨Elkies28.K28R054.datum100.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135455 : Fin 149155) 115751
    Elkies28.K28R054.datum100.translatedRoot Elkies28.K28R054.datum101.translatedRoot Elkies28.K28R054.datum102.translatedRoot
    Elkies28.K28R054.datum100.exponent Elkies28.K28R054.datum101.exponent Elkies28.K28R054.datum102.exponent
    Elkies28.K28R054.datum100.root Elkies28.K28R054.datum101.root Elkies28.K28R054.datum102.root
    10917 10918 10919
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum100 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum100 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum100 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10917, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum101 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum101 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum101 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10918, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum102 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum102 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum102 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10919, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135455) =
      [(10917, 2), (10918, 2), (10919, 2)])

/-- Fully split scalar CSR row 135456, above 115807. -/
theorem row_135456 : ordinaryPi (FullData.A.row (135456 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 115807) := ⟨Elkies28.K28R054.datum109.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135456 : Fin 149155) 115807
    Elkies28.K28R054.datum109.translatedRoot Elkies28.K28R054.datum110.translatedRoot Elkies28.K28R054.datum111.translatedRoot
    Elkies28.K28R054.datum109.exponent Elkies28.K28R054.datum110.exponent Elkies28.K28R054.datum111.exponent
    Elkies28.K28R054.datum109.root Elkies28.K28R054.datum110.root Elkies28.K28R054.datum111.root
    10926 10927 10928
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum109 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum109 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum109 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10926, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum110 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum110 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum110 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10927, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum111 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum111 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum111 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10928, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135456) =
      [(10926, 2), (10927, 2), (10928, 2)])

/-- Fully split scalar CSR row 135457, above 115879. -/
theorem row_135457 : ordinaryPi (FullData.A.row (135457 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 115879) := ⟨Elkies28.K28R054.datum120.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135457 : Fin 149155) 115879
    Elkies28.K28R054.datum120.translatedRoot Elkies28.K28R054.datum121.translatedRoot Elkies28.K28R054.datum122.translatedRoot
    Elkies28.K28R054.datum120.exponent Elkies28.K28R054.datum121.exponent Elkies28.K28R054.datum122.exponent
    Elkies28.K28R054.datum120.root Elkies28.K28R054.datum121.root Elkies28.K28R054.datum122.root
    10937 10938 10939
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum120 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum120 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum120 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10937, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum121 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum121 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum121 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10938, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum122 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum122 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum122 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10939, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135457) =
      [(10937, 2), (10938, 2), (10939, 2)])

/-- Fully split scalar CSR row 135458, above 115981. -/
theorem row_135458 : ordinaryPi (FullData.A.row (135458 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 115981) := ⟨Elkies28.K28R054.datum127.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135458 : Fin 149155) 115981
    Elkies28.K28R054.datum127.translatedRoot Elkies28.K28R054.datum128.translatedRoot Elkies28.K28R054.datum129.translatedRoot
    Elkies28.K28R054.datum127.exponent Elkies28.K28R054.datum128.exponent Elkies28.K28R054.datum129.exponent
    Elkies28.K28R054.datum127.root Elkies28.K28R054.datum128.root Elkies28.K28R054.datum129.root
    10944 10945 10946
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum127 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum127 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum127 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10944, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum128 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum128 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum128 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10945, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum129 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum129 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum129 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10946, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135458) =
      [(10944, 2), (10945, 2), (10946, 2)])

/-- Fully split scalar CSR row 135459, above 115987. -/
theorem row_135459 : ordinaryPi (FullData.A.row (135459 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 115987) := ⟨Elkies28.K28R054.datum130.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135459 : Fin 149155) 115987
    Elkies28.K28R054.datum130.translatedRoot Elkies28.K28R054.datum131.translatedRoot Elkies28.K28R054.datum132.translatedRoot
    Elkies28.K28R054.datum130.exponent Elkies28.K28R054.datum131.exponent Elkies28.K28R054.datum132.exponent
    Elkies28.K28R054.datum130.root Elkies28.K28R054.datum131.root Elkies28.K28R054.datum132.root
    10947 10948 10949
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum130 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum130 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum130 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10947, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum131 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum131 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum131 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10948, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum132 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum132 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum132 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10949, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135459) =
      [(10947, 2), (10948, 2), (10949, 2)])

/-- Fully split scalar CSR row 135460, above 116009. -/
theorem row_135460 : ordinaryPi (FullData.A.row (135460 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 116009) := ⟨Elkies28.K28R054.datum133.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135460 : Fin 149155) 116009
    Elkies28.K28R054.datum133.translatedRoot Elkies28.K28R054.datum134.translatedRoot Elkies28.K28R054.datum135.translatedRoot
    Elkies28.K28R054.datum133.exponent Elkies28.K28R054.datum134.exponent Elkies28.K28R054.datum135.exponent
    Elkies28.K28R054.datum133.root Elkies28.K28R054.datum134.root Elkies28.K28R054.datum135.root
    10950 10951 10952
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum133 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum133 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum133 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10950, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum134 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum134 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum134 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10951, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum135 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum135 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum135 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10952, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135460) =
      [(10950, 2), (10951, 2), (10952, 2)])

/-- Fully split scalar CSR row 135461, above 116041. -/
theorem row_135461 : ordinaryPi (FullData.A.row (135461 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 116041) := ⟨Elkies28.K28R054.datum136.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135461 : Fin 149155) 116041
    Elkies28.K28R054.datum136.translatedRoot Elkies28.K28R054.datum137.translatedRoot Elkies28.K28R054.datum138.translatedRoot
    Elkies28.K28R054.datum136.exponent Elkies28.K28R054.datum137.exponent Elkies28.K28R054.datum138.exponent
    Elkies28.K28R054.datum136.root Elkies28.K28R054.datum137.root Elkies28.K28R054.datum138.root
    10953 10954 10955
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum136 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum136 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum136 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10953, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum137 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum137 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum137 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10954, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum138 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum138 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum138 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10955, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135461) =
      [(10953, 2), (10954, 2), (10955, 2)])

/-- Fully split scalar CSR row 135462, above 116177. -/
theorem row_135462 : ordinaryPi (FullData.A.row (135462 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 116177) := ⟨Elkies28.K28R054.datum146.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135462 : Fin 149155) 116177
    Elkies28.K28R054.datum146.translatedRoot Elkies28.K28R054.datum147.translatedRoot Elkies28.K28R054.datum148.translatedRoot
    Elkies28.K28R054.datum146.exponent Elkies28.K28R054.datum147.exponent Elkies28.K28R054.datum148.exponent
    Elkies28.K28R054.datum146.root Elkies28.K28R054.datum147.root Elkies28.K28R054.datum148.root
    10963 10964 10965
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum146 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum146 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum146 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10963, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum147 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum147 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum147 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10964, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum148 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum148 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum148 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10965, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135462) =
      [(10963, 2), (10964, 2), (10965, 2)])

/-- Fully split scalar CSR row 135463, above 116257. -/
theorem row_135463 : ordinaryPi (FullData.A.row (135463 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 116257) := ⟨Elkies28.K28R054.datum152.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135463 : Fin 149155) 116257
    Elkies28.K28R054.datum152.translatedRoot Elkies28.K28R054.datum153.translatedRoot Elkies28.K28R054.datum154.translatedRoot
    Elkies28.K28R054.datum152.exponent Elkies28.K28R054.datum153.exponent Elkies28.K28R054.datum154.exponent
    Elkies28.K28R054.datum152.root Elkies28.K28R054.datum153.root Elkies28.K28R054.datum154.root
    10969 10970 10971
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum152 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum152 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum152 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10969, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum153 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum153 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum153 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10970, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum154 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum154 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum154 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10971, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135463) =
      [(10969, 2), (10970, 2), (10971, 2)])

/-- Fully split scalar CSR row 135464, above 116279. -/
theorem row_135464 : ordinaryPi (FullData.A.row (135464 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 116279) := ⟨Elkies28.K28R054.datum155.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135464 : Fin 149155) 116279
    Elkies28.K28R054.datum155.translatedRoot Elkies28.K28R054.datum156.translatedRoot Elkies28.K28R054.datum157.translatedRoot
    Elkies28.K28R054.datum155.exponent Elkies28.K28R054.datum156.exponent Elkies28.K28R054.datum157.exponent
    Elkies28.K28R054.datum155.root Elkies28.K28R054.datum156.root Elkies28.K28R054.datum157.root
    10972 10973 10974
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum155 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum155 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum155 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10972, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum156 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum156 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum156 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10973, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum157 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum157 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum157 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10974, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135464) =
      [(10972, 2), (10973, 2), (10974, 2)])

/-- Fully split scalar CSR row 135465, above 116351. -/
theorem row_135465 : ordinaryPi (FullData.A.row (135465 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 116351) := ⟨Elkies28.K28R054.datum159.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135465 : Fin 149155) 116351
    Elkies28.K28R054.datum159.translatedRoot Elkies28.K28R054.datum160.translatedRoot Elkies28.K28R054.datum161.translatedRoot
    Elkies28.K28R054.datum159.exponent Elkies28.K28R054.datum160.exponent Elkies28.K28R054.datum161.exponent
    Elkies28.K28R054.datum159.root Elkies28.K28R054.datum160.root Elkies28.K28R054.datum161.root
    10976 10977 10978
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum159 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum159 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum159 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10976, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum160 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum160 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum160 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10977, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum161 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum161 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum161 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10978, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135465) =
      [(10976, 2), (10977, 2), (10978, 2)])

/-- Fully split scalar CSR row 135466, above 116579. -/
theorem row_135466 : ordinaryPi (FullData.A.row (135466 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 116579) := ⟨Elkies28.K28R054.datum175.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135466 : Fin 149155) 116579
    Elkies28.K28R054.datum175.translatedRoot Elkies28.K28R054.datum176.translatedRoot Elkies28.K28R054.datum177.translatedRoot
    Elkies28.K28R054.datum175.exponent Elkies28.K28R054.datum176.exponent Elkies28.K28R054.datum177.exponent
    Elkies28.K28R054.datum175.root Elkies28.K28R054.datum176.root Elkies28.K28R054.datum177.root
    10992 10993 10994
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum175 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum175 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum175 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10992, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum176 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum176 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum176 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10993, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum177 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum177 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum177 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10994, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135466) =
      [(10992, 2), (10993, 2), (10994, 2)])

/-- Fully split scalar CSR row 135467, above 116593. -/
theorem row_135467 : ordinaryPi (FullData.A.row (135467 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 116593) := ⟨Elkies28.K28R054.datum178.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135467 : Fin 149155) 116593
    Elkies28.K28R054.datum178.translatedRoot Elkies28.K28R054.datum179.translatedRoot Elkies28.K28R054.datum180.translatedRoot
    Elkies28.K28R054.datum178.exponent Elkies28.K28R054.datum179.exponent Elkies28.K28R054.datum180.exponent
    Elkies28.K28R054.datum178.root Elkies28.K28R054.datum179.root Elkies28.K28R054.datum180.root
    10995 10996 10997
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum178 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum178 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum178 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10995, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum179 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum179 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum179 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10996, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum180 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum180 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum180 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10997, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135467) =
      [(10995, 2), (10996, 2), (10997, 2)])

/-- Fully split scalar CSR row 135468, above 116663. -/
theorem row_135468 : ordinaryPi (FullData.A.row (135468 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 116663) := ⟨Elkies28.K28R054.datum182.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135468 : Fin 149155) 116663
    Elkies28.K28R054.datum182.translatedRoot Elkies28.K28R054.datum183.translatedRoot Elkies28.K28R054.datum184.translatedRoot
    Elkies28.K28R054.datum182.exponent Elkies28.K28R054.datum183.exponent Elkies28.K28R054.datum184.exponent
    Elkies28.K28R054.datum182.root Elkies28.K28R054.datum183.root Elkies28.K28R054.datum184.root
    10999 11000 11001
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum182 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum182 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum182 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10999, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum183 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum183 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum183 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11000, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum184 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum184 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum184 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11001, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135468) =
      [(10999, 2), (11000, 2), (11001, 2)])

/-- Fully split scalar CSR row 135469, above 116731. -/
theorem row_135469 : ordinaryPi (FullData.A.row (135469 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 116731) := ⟨Elkies28.K28R054.datum186.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135469 : Fin 149155) 116731
    Elkies28.K28R054.datum186.translatedRoot Elkies28.K28R054.datum187.translatedRoot Elkies28.K28R054.datum188.translatedRoot
    Elkies28.K28R054.datum186.exponent Elkies28.K28R054.datum187.exponent Elkies28.K28R054.datum188.exponent
    Elkies28.K28R054.datum186.root Elkies28.K28R054.datum187.root Elkies28.K28R054.datum188.root
    11003 11004 11005
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum186 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum186 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum186 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11003, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum187 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum187 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum187 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11004, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum188 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum188 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum188 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11005, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135469) =
      [(11003, 2), (11004, 2), (11005, 2)])

/-- Fully split scalar CSR row 135470, above 116791. -/
theorem row_135470 : ordinaryPi (FullData.A.row (135470 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 116791) := ⟨Elkies28.K28R054.datum190.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135470 : Fin 149155) 116791
    Elkies28.K28R054.datum190.translatedRoot Elkies28.K28R054.datum191.translatedRoot Elkies28.K28R054.datum192.translatedRoot
    Elkies28.K28R054.datum190.exponent Elkies28.K28R054.datum191.exponent Elkies28.K28R054.datum192.exponent
    Elkies28.K28R054.datum190.root Elkies28.K28R054.datum191.root Elkies28.K28R054.datum192.root
    11007 11008 11009
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum190 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum190 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum190 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11007, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum191 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum191 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum191 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11008, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum192 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum192 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum192 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11009, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135470) =
      [(11007, 2), (11008, 2), (11009, 2)])

/-- Fully split scalar CSR row 135471, above 116881. -/
theorem row_135471 : ordinaryPi (FullData.A.row (135471 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 116881) := ⟨Elkies28.K28R054.datum198.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135471 : Fin 149155) 116881
    Elkies28.K28R054.datum198.translatedRoot Elkies28.K28R054.datum199.translatedRoot Elkies28.K28R055.datum000.translatedRoot
    Elkies28.K28R054.datum198.exponent Elkies28.K28R054.datum199.exponent Elkies28.K28R055.datum000.exponent
    Elkies28.K28R054.datum198.root Elkies28.K28R054.datum199.root Elkies28.K28R055.datum000.root
    11015 11016 11017
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum198 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum198 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum198 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11015, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum199 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum199 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum199 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11016, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum000 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum000 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum000 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11017, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135471) =
      [(11015, 2), (11016, 2), (11017, 2)])

/-- Fully split scalar CSR row 135472, above 116903. -/
theorem row_135472 : ordinaryPi (FullData.A.row (135472 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 116903) := ⟨Elkies28.K28R055.datum001.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135472 : Fin 149155) 116903
    Elkies28.K28R055.datum001.translatedRoot Elkies28.K28R055.datum002.translatedRoot Elkies28.K28R055.datum003.translatedRoot
    Elkies28.K28R055.datum001.exponent Elkies28.K28R055.datum002.exponent Elkies28.K28R055.datum003.exponent
    Elkies28.K28R055.datum001.root Elkies28.K28R055.datum002.root Elkies28.K28R055.datum003.root
    11018 11019 11020
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum001 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum001 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum001 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11018, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum002 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum002 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum002 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11019, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum003 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum003 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum003 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11020, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135472) =
      [(11018, 2), (11019, 2), (11020, 2)])

/-- Fully split scalar CSR row 135473, above 116923. -/
theorem row_135473 : ordinaryPi (FullData.A.row (135473 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 116923) := ⟨Elkies28.K28R055.datum005.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135473 : Fin 149155) 116923
    Elkies28.K28R055.datum005.translatedRoot Elkies28.K28R055.datum006.translatedRoot Elkies28.K28R055.datum007.translatedRoot
    Elkies28.K28R055.datum005.exponent Elkies28.K28R055.datum006.exponent Elkies28.K28R055.datum007.exponent
    Elkies28.K28R055.datum005.root Elkies28.K28R055.datum006.root Elkies28.K28R055.datum007.root
    11022 11023 11024
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum005 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum005 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum005 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11022, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum006 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum006 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum006 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11023, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum007 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum007 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum007 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11024, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135473) =
      [(11022, 2), (11023, 2), (11024, 2)])

/-- Fully split scalar CSR row 135474, above 116933. -/
theorem row_135474 : ordinaryPi (FullData.A.row (135474 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 116933) := ⟨Elkies28.K28R055.datum010.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135474 : Fin 149155) 116933
    Elkies28.K28R055.datum010.translatedRoot Elkies28.K28R055.datum011.translatedRoot Elkies28.K28R055.datum012.translatedRoot
    Elkies28.K28R055.datum010.exponent Elkies28.K28R055.datum011.exponent Elkies28.K28R055.datum012.exponent
    Elkies28.K28R055.datum010.root Elkies28.K28R055.datum011.root Elkies28.K28R055.datum012.root
    11027 11028 11029
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum010 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum010 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum010 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11027, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum011 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum011 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum011 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11028, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum012 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum012 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum012 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11029, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135474) =
      [(11027, 2), (11028, 2), (11029, 2)])

/-- Fully split scalar CSR row 135475, above 117023. -/
theorem row_135475 : ordinaryPi (FullData.A.row (135475 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 117023) := ⟨Elkies28.K28R055.datum020.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135475 : Fin 149155) 117023
    Elkies28.K28R055.datum020.translatedRoot Elkies28.K28R055.datum021.translatedRoot Elkies28.K28R055.datum022.translatedRoot
    Elkies28.K28R055.datum020.exponent Elkies28.K28R055.datum021.exponent Elkies28.K28R055.datum022.exponent
    Elkies28.K28R055.datum020.root Elkies28.K28R055.datum021.root Elkies28.K28R055.datum022.root
    11037 11038 11039
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum020 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum020 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum020 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11037, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum021 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum021 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum021 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11038, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum022 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum022 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum022 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11039, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135475) =
      [(11037, 2), (11038, 2), (11039, 2)])

/-- Fully split scalar CSR row 135476, above 117101. -/
theorem row_135476 : ordinaryPi (FullData.A.row (135476 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 117101) := ⟨Elkies28.K28R055.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135476 : Fin 149155) 117101
    Elkies28.K28R055.datum026.translatedRoot Elkies28.K28R055.datum027.translatedRoot Elkies28.K28R055.datum028.translatedRoot
    Elkies28.K28R055.datum026.exponent Elkies28.K28R055.datum027.exponent Elkies28.K28R055.datum028.exponent
    Elkies28.K28R055.datum026.root Elkies28.K28R055.datum027.root Elkies28.K28R055.datum028.root
    11043 11044 11045
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum026 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum026 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum026 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11043, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum027 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum027 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum027 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11044, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum028 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum028 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum028 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11045, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135476) =
      [(11043, 2), (11044, 2), (11045, 2)])

/-- Fully split scalar CSR row 135477, above 117209. -/
theorem row_135477 : ordinaryPi (FullData.A.row (135477 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 117209) := ⟨Elkies28.K28R055.datum035.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135477 : Fin 149155) 117209
    Elkies28.K28R055.datum035.translatedRoot Elkies28.K28R055.datum036.translatedRoot Elkies28.K28R055.datum037.translatedRoot
    Elkies28.K28R055.datum035.exponent Elkies28.K28R055.datum036.exponent Elkies28.K28R055.datum037.exponent
    Elkies28.K28R055.datum035.root Elkies28.K28R055.datum036.root Elkies28.K28R055.datum037.root
    11052 11053 11054
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum035 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum035 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum035 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11052, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum036 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum036 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum036 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11053, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum037 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum037 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum037 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11054, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135477) =
      [(11052, 2), (11053, 2), (11054, 2)])

/-- Fully split scalar CSR row 135478, above 117241. -/
theorem row_135478 : ordinaryPi (FullData.A.row (135478 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 117241) := ⟨Elkies28.K28R055.datum040.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135478 : Fin 149155) 117241
    Elkies28.K28R055.datum040.translatedRoot Elkies28.K28R055.datum041.translatedRoot Elkies28.K28R055.datum042.translatedRoot
    Elkies28.K28R055.datum040.exponent Elkies28.K28R055.datum041.exponent Elkies28.K28R055.datum042.exponent
    Elkies28.K28R055.datum040.root Elkies28.K28R055.datum041.root Elkies28.K28R055.datum042.root
    11057 11058 11059
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum040 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum040 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum040 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11057, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum041 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum041 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum041 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11058, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum042 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum042 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum042 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11059, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135478) =
      [(11057, 2), (11058, 2), (11059, 2)])

/-- Fully split scalar CSR row 135479, above 117251. -/
theorem row_135479 : ordinaryPi (FullData.A.row (135479 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 117251) := ⟨Elkies28.K28R055.datum043.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135479 : Fin 149155) 117251
    Elkies28.K28R055.datum043.translatedRoot Elkies28.K28R055.datum044.translatedRoot Elkies28.K28R055.datum045.translatedRoot
    Elkies28.K28R055.datum043.exponent Elkies28.K28R055.datum044.exponent Elkies28.K28R055.datum045.exponent
    Elkies28.K28R055.datum043.root Elkies28.K28R055.datum044.root Elkies28.K28R055.datum045.root
    11060 11061 11062
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum043 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum043 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum043 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11060, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum044 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum044 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum044 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11061, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum045 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum045 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum045 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11062, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135479) =
      [(11060, 2), (11061, 2), (11062, 2)])

/-- Fully split scalar CSR row 135480, above 117353. -/
theorem row_135480 : ordinaryPi (FullData.A.row (135480 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 117353) := ⟨Elkies28.K28R055.datum051.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135480 : Fin 149155) 117353
    Elkies28.K28R055.datum051.translatedRoot Elkies28.K28R055.datum052.translatedRoot Elkies28.K28R055.datum053.translatedRoot
    Elkies28.K28R055.datum051.exponent Elkies28.K28R055.datum052.exponent Elkies28.K28R055.datum053.exponent
    Elkies28.K28R055.datum051.root Elkies28.K28R055.datum052.root Elkies28.K28R055.datum053.root
    11068 11069 11070
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum051 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum051 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum051 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11068, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum052 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum052 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum052 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11069, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum053 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum053 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum053 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11070, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135480) =
      [(11068, 2), (11069, 2), (11070, 2)])

/-- Fully split scalar CSR row 135481, above 117431. -/
theorem row_135481 : ordinaryPi (FullData.A.row (135481 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 117431) := ⟨Elkies28.K28R055.datum059.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135481 : Fin 149155) 117431
    Elkies28.K28R055.datum059.translatedRoot Elkies28.K28R055.datum060.translatedRoot Elkies28.K28R055.datum061.translatedRoot
    Elkies28.K28R055.datum059.exponent Elkies28.K28R055.datum060.exponent Elkies28.K28R055.datum061.exponent
    Elkies28.K28R055.datum059.root Elkies28.K28R055.datum060.root Elkies28.K28R055.datum061.root
    11076 11077 11078
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum059 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum059 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum059 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11076, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum060 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum060 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum060 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11077, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum061 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum061 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum061 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11078, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135481) =
      [(11076, 2), (11077, 2), (11078, 2)])

/-- Fully split scalar CSR row 135482, above 117437. -/
theorem row_135482 : ordinaryPi (FullData.A.row (135482 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 117437) := ⟨Elkies28.K28R055.datum062.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135482 : Fin 149155) 117437
    Elkies28.K28R055.datum062.translatedRoot Elkies28.K28R055.datum063.translatedRoot Elkies28.K28R055.datum064.translatedRoot
    Elkies28.K28R055.datum062.exponent Elkies28.K28R055.datum063.exponent Elkies28.K28R055.datum064.exponent
    Elkies28.K28R055.datum062.root Elkies28.K28R055.datum063.root Elkies28.K28R055.datum064.root
    11079 11080 11081
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum062 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum062 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum062 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11079, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum063 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum063 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum063 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11080, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum064 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum064 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum064 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11081, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135482) =
      [(11079, 2), (11080, 2), (11081, 2)])

/-- Fully split scalar CSR row 135483, above 117497. -/
theorem row_135483 : ordinaryPi (FullData.A.row (135483 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 117497) := ⟨Elkies28.K28R055.datum066.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135483 : Fin 149155) 117497
    Elkies28.K28R055.datum066.translatedRoot Elkies28.K28R055.datum067.translatedRoot Elkies28.K28R055.datum068.translatedRoot
    Elkies28.K28R055.datum066.exponent Elkies28.K28R055.datum067.exponent Elkies28.K28R055.datum068.exponent
    Elkies28.K28R055.datum066.root Elkies28.K28R055.datum067.root Elkies28.K28R055.datum068.root
    11083 11084 11085
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum066 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum066 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum066 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11083, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum067 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum067 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum067 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11084, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum068 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum068 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum068 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11085, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135483) =
      [(11083, 2), (11084, 2), (11085, 2)])

/-- Fully split scalar CSR row 135484, above 117503. -/
theorem row_135484 : ordinaryPi (FullData.A.row (135484 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 117503) := ⟨Elkies28.K28R055.datum069.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135484 : Fin 149155) 117503
    Elkies28.K28R055.datum069.translatedRoot Elkies28.K28R055.datum070.translatedRoot Elkies28.K28R055.datum071.translatedRoot
    Elkies28.K28R055.datum069.exponent Elkies28.K28R055.datum070.exponent Elkies28.K28R055.datum071.exponent
    Elkies28.K28R055.datum069.root Elkies28.K28R055.datum070.root Elkies28.K28R055.datum071.root
    11086 11087 11088
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum069 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum069 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum069 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum070 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum070 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum070 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11087, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum071 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum071 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum071 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11088, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135484) =
      [(11086, 2), (11087, 2), (11088, 2)])

/-- Fully split scalar CSR row 135485, above 117517. -/
theorem row_135485 : ordinaryPi (FullData.A.row (135485 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 117517) := ⟨Elkies28.K28R055.datum073.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135485 : Fin 149155) 117517
    Elkies28.K28R055.datum073.translatedRoot Elkies28.K28R055.datum074.translatedRoot Elkies28.K28R055.datum075.translatedRoot
    Elkies28.K28R055.datum073.exponent Elkies28.K28R055.datum074.exponent Elkies28.K28R055.datum075.exponent
    Elkies28.K28R055.datum073.root Elkies28.K28R055.datum074.root Elkies28.K28R055.datum075.root
    11090 11091 11092
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum073 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum073 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum073 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11090, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum074 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum074 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum074 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum075 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum075 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum075 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11092, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135485) =
      [(11090, 2), (11091, 2), (11092, 2)])

/-- Fully split scalar CSR row 135486, above 117659. -/
theorem row_135486 : ordinaryPi (FullData.A.row (135486 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 117659) := ⟨Elkies28.K28R055.datum083.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135486 : Fin 149155) 117659
    Elkies28.K28R055.datum083.translatedRoot Elkies28.K28R055.datum084.translatedRoot Elkies28.K28R055.datum085.translatedRoot
    Elkies28.K28R055.datum083.exponent Elkies28.K28R055.datum084.exponent Elkies28.K28R055.datum085.exponent
    Elkies28.K28R055.datum083.root Elkies28.K28R055.datum084.root Elkies28.K28R055.datum085.root
    11100 11101 11102
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum083 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum083 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum083 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11100, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum084 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum084 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum084 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11101, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum085 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum085 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum085 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11102, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135486) =
      [(11100, 2), (11101, 2), (11102, 2)])

/-- Fully split scalar CSR row 135487, above 117701. -/
theorem row_135487 : ordinaryPi (FullData.A.row (135487 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 117701) := ⟨Elkies28.K28R055.datum089.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135487 : Fin 149155) 117701
    Elkies28.K28R055.datum089.translatedRoot Elkies28.K28R055.datum090.translatedRoot Elkies28.K28R055.datum091.translatedRoot
    Elkies28.K28R055.datum089.exponent Elkies28.K28R055.datum090.exponent Elkies28.K28R055.datum091.exponent
    Elkies28.K28R055.datum089.root Elkies28.K28R055.datum090.root Elkies28.K28R055.datum091.root
    11106 11107 11108
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum089 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum089 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum089 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11106, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum090 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum090 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum090 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11107, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum091 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum091 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum091 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11108, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135487) =
      [(11106, 2), (11107, 2), (11108, 2)])

/-- Fully split scalar CSR row 135488, above 117703. -/
theorem row_135488 : ordinaryPi (FullData.A.row (135488 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 117703) := ⟨Elkies28.K28R055.datum092.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135488 : Fin 149155) 117703
    Elkies28.K28R055.datum092.translatedRoot Elkies28.K28R055.datum093.translatedRoot Elkies28.K28R055.datum094.translatedRoot
    Elkies28.K28R055.datum092.exponent Elkies28.K28R055.datum093.exponent Elkies28.K28R055.datum094.exponent
    Elkies28.K28R055.datum092.root Elkies28.K28R055.datum093.root Elkies28.K28R055.datum094.root
    11109 11110 11111
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum092 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum092 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum092 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11109, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum093 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum093 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum093 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum094 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum094 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum094 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11111, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135488) =
      [(11109, 2), (11110, 2), (11111, 2)])

/-- Fully split scalar CSR row 135489, above 117709. -/
theorem row_135489 : ordinaryPi (FullData.A.row (135489 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 117709) := ⟨Elkies28.K28R055.datum095.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135489 : Fin 149155) 117709
    Elkies28.K28R055.datum095.translatedRoot Elkies28.K28R055.datum096.translatedRoot Elkies28.K28R055.datum097.translatedRoot
    Elkies28.K28R055.datum095.exponent Elkies28.K28R055.datum096.exponent Elkies28.K28R055.datum097.exponent
    Elkies28.K28R055.datum095.root Elkies28.K28R055.datum096.root Elkies28.K28R055.datum097.root
    11112 11113 11114
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum095 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum095 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum095 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11112, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum096 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum096 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum096 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11113, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum097 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum097 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum097 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11114, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135489) =
      [(11112, 2), (11113, 2), (11114, 2)])

/-- Fully split scalar CSR row 135490, above 117721. -/
theorem row_135490 : ordinaryPi (FullData.A.row (135490 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 117721) := ⟨Elkies28.K28R055.datum098.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135490 : Fin 149155) 117721
    Elkies28.K28R055.datum098.translatedRoot Elkies28.K28R055.datum099.translatedRoot Elkies28.K28R055.datum100.translatedRoot
    Elkies28.K28R055.datum098.exponent Elkies28.K28R055.datum099.exponent Elkies28.K28R055.datum100.exponent
    Elkies28.K28R055.datum098.root Elkies28.K28R055.datum099.root Elkies28.K28R055.datum100.root
    11115 11116 11117
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum098 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum098 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum098 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11115, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum099 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum099 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum099 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11116, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum100 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum100 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum100 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11117, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135490) =
      [(11115, 2), (11116, 2), (11117, 2)])

/-- Fully split scalar CSR row 135491, above 117727. -/
theorem row_135491 : ordinaryPi (FullData.A.row (135491 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 117727) := ⟨Elkies28.K28R055.datum101.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135491 : Fin 149155) 117727
    Elkies28.K28R055.datum101.translatedRoot Elkies28.K28R055.datum102.translatedRoot Elkies28.K28R055.datum103.translatedRoot
    Elkies28.K28R055.datum101.exponent Elkies28.K28R055.datum102.exponent Elkies28.K28R055.datum103.exponent
    Elkies28.K28R055.datum101.root Elkies28.K28R055.datum102.root Elkies28.K28R055.datum103.root
    11118 11119 11120
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum101 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum101 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum101 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11118, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum102 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum102 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum102 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11119, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum103 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum103 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum103 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11120, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135491) =
      [(11118, 2), (11119, 2), (11120, 2)])

/-- Fully split scalar CSR row 135492, above 117757. -/
theorem row_135492 : ordinaryPi (FullData.A.row (135492 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 117757) := ⟨Elkies28.K28R055.datum105.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135492 : Fin 149155) 117757
    Elkies28.K28R055.datum105.translatedRoot Elkies28.K28R055.datum106.translatedRoot Elkies28.K28R055.datum107.translatedRoot
    Elkies28.K28R055.datum105.exponent Elkies28.K28R055.datum106.exponent Elkies28.K28R055.datum107.exponent
    Elkies28.K28R055.datum105.root Elkies28.K28R055.datum106.root Elkies28.K28R055.datum107.root
    11122 11123 11124
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum105 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum105 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum105 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11122, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum106 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum106 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum106 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11123, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum107 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum107 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum107 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11124, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135492) =
      [(11122, 2), (11123, 2), (11124, 2)])

/-- Fully split scalar CSR row 135493, above 117773. -/
theorem row_135493 : ordinaryPi (FullData.A.row (135493 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 117773) := ⟨Elkies28.K28R055.datum109.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135493 : Fin 149155) 117773
    Elkies28.K28R055.datum109.translatedRoot Elkies28.K28R055.datum110.translatedRoot Elkies28.K28R055.datum111.translatedRoot
    Elkies28.K28R055.datum109.exponent Elkies28.K28R055.datum110.exponent Elkies28.K28R055.datum111.exponent
    Elkies28.K28R055.datum109.root Elkies28.K28R055.datum110.root Elkies28.K28R055.datum111.root
    11126 11127 11128
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum109 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum109 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum109 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11126, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum110 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum110 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum110 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11127, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum111 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum111 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum111 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11128, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135493) =
      [(11126, 2), (11127, 2), (11128, 2)])

/-- Fully split scalar CSR row 135494, above 117877. -/
theorem row_135494 : ordinaryPi (FullData.A.row (135494 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 117877) := ⟨Elkies28.K28R055.datum119.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135494 : Fin 149155) 117877
    Elkies28.K28R055.datum119.translatedRoot Elkies28.K28R055.datum120.translatedRoot Elkies28.K28R055.datum121.translatedRoot
    Elkies28.K28R055.datum119.exponent Elkies28.K28R055.datum120.exponent Elkies28.K28R055.datum121.exponent
    Elkies28.K28R055.datum119.root Elkies28.K28R055.datum120.root Elkies28.K28R055.datum121.root
    11136 11137 11138
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum119 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum119 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum119 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11136, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum120 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum120 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum120 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11137, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum121 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum121 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum121 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11138, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135494) =
      [(11136, 2), (11137, 2), (11138, 2)])

/-- Fully split scalar CSR row 135495, above 117899. -/
theorem row_135495 : ordinaryPi (FullData.A.row (135495 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 117899) := ⟨Elkies28.K28R055.datum124.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135495 : Fin 149155) 117899
    Elkies28.K28R055.datum124.translatedRoot Elkies28.K28R055.datum125.translatedRoot Elkies28.K28R055.datum126.translatedRoot
    Elkies28.K28R055.datum124.exponent Elkies28.K28R055.datum125.exponent Elkies28.K28R055.datum126.exponent
    Elkies28.K28R055.datum124.root Elkies28.K28R055.datum125.root Elkies28.K28R055.datum126.root
    11141 11142 11143
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum124 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum124 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum124 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11141, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum125 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum125 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum125 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11142, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum126 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum126 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum126 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11143, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135495) =
      [(11141, 2), (11142, 2), (11143, 2)])

/-- Fully split scalar CSR row 135496, above 117937. -/
theorem row_135496 : ordinaryPi (FullData.A.row (135496 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 117937) := ⟨Elkies28.K28R055.datum129.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135496 : Fin 149155) 117937
    Elkies28.K28R055.datum129.translatedRoot Elkies28.K28R055.datum130.translatedRoot Elkies28.K28R055.datum131.translatedRoot
    Elkies28.K28R055.datum129.exponent Elkies28.K28R055.datum130.exponent Elkies28.K28R055.datum131.exponent
    Elkies28.K28R055.datum129.root Elkies28.K28R055.datum130.root Elkies28.K28R055.datum131.root
    11146 11147 11148
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum129 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum129 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum129 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11146, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum130 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum130 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum130 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11147, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum131 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum131 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum131 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11148, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135496) =
      [(11146, 2), (11147, 2), (11148, 2)])

/-- Fully split scalar CSR row 135497, above 117991. -/
theorem row_135497 : ordinaryPi (FullData.A.row (135497 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 117991) := ⟨Elkies28.K28R055.datum135.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135497 : Fin 149155) 117991
    Elkies28.K28R055.datum135.translatedRoot Elkies28.K28R055.datum136.translatedRoot Elkies28.K28R055.datum137.translatedRoot
    Elkies28.K28R055.datum135.exponent Elkies28.K28R055.datum136.exponent Elkies28.K28R055.datum137.exponent
    Elkies28.K28R055.datum135.root Elkies28.K28R055.datum136.root Elkies28.K28R055.datum137.root
    11152 11153 11154
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum135 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum135 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum135 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11152, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum136 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum136 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum136 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11153, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum137 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum137 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum137 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11154, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135497) =
      [(11152, 2), (11153, 2), (11154, 2)])

/-- Fully split scalar CSR row 135498, above 118037. -/
theorem row_135498 : ordinaryPi (FullData.A.row (135498 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 118037) := ⟨Elkies28.K28R055.datum139.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135498 : Fin 149155) 118037
    Elkies28.K28R055.datum139.translatedRoot Elkies28.K28R055.datum140.translatedRoot Elkies28.K28R055.datum141.translatedRoot
    Elkies28.K28R055.datum139.exponent Elkies28.K28R055.datum140.exponent Elkies28.K28R055.datum141.exponent
    Elkies28.K28R055.datum139.root Elkies28.K28R055.datum140.root Elkies28.K28R055.datum141.root
    11156 11157 11158
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum139 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum139 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum139 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11156, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum140 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum140 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum140 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11157, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum141 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum141 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum141 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11158, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135498) =
      [(11156, 2), (11157, 2), (11158, 2)])

/-- Fully split scalar CSR row 135499, above 118127. -/
theorem row_135499 : ordinaryPi (FullData.A.row (135499 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 118127) := ⟨Elkies28.K28R055.datum144.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135499 : Fin 149155) 118127
    Elkies28.K28R055.datum144.translatedRoot Elkies28.K28R055.datum145.translatedRoot Elkies28.K28R055.datum146.translatedRoot
    Elkies28.K28R055.datum144.exponent Elkies28.K28R055.datum145.exponent Elkies28.K28R055.datum146.exponent
    Elkies28.K28R055.datum144.root Elkies28.K28R055.datum145.root Elkies28.K28R055.datum146.root
    11161 11162 11163
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum144 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum144 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum144 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum145 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum145 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum145 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11162, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum146 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum146 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum146 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11163, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135499) =
      [(11161, 2), (11162, 2), (11163, 2)])

/-- Fully split scalar CSR row 135500, above 118249. -/
theorem row_135500 : ordinaryPi (FullData.A.row (135500 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 118249) := ⟨Elkies28.K28R055.datum153.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135500 : Fin 149155) 118249
    Elkies28.K28R055.datum153.translatedRoot Elkies28.K28R055.datum154.translatedRoot Elkies28.K28R055.datum155.translatedRoot
    Elkies28.K28R055.datum153.exponent Elkies28.K28R055.datum154.exponent Elkies28.K28R055.datum155.exponent
    Elkies28.K28R055.datum153.root Elkies28.K28R055.datum154.root Elkies28.K28R055.datum155.root
    11170 11171 11172
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum153 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum153 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum153 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11170, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum154 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum154 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum154 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11171, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum155 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum155 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum155 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11172, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135500) =
      [(11170, 2), (11171, 2), (11172, 2)])

/-- Fully split scalar CSR row 135501, above 118277. -/
theorem row_135501 : ordinaryPi (FullData.A.row (135501 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 118277) := ⟨Elkies28.K28R055.datum158.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135501 : Fin 149155) 118277
    Elkies28.K28R055.datum158.translatedRoot Elkies28.K28R055.datum159.translatedRoot Elkies28.K28R055.datum160.translatedRoot
    Elkies28.K28R055.datum158.exponent Elkies28.K28R055.datum159.exponent Elkies28.K28R055.datum160.exponent
    Elkies28.K28R055.datum158.root Elkies28.K28R055.datum159.root Elkies28.K28R055.datum160.root
    11175 11176 11177
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum158 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum158 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum158 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11175, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum159 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum159 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum159 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11176, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum160 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum160 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum160 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11177, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135501) =
      [(11175, 2), (11176, 2), (11177, 2)])

/-- Fully split scalar CSR row 135502, above 118297. -/
theorem row_135502 : ordinaryPi (FullData.A.row (135502 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 118297) := ⟨Elkies28.K28R055.datum161.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135502 : Fin 149155) 118297
    Elkies28.K28R055.datum161.translatedRoot Elkies28.K28R055.datum162.translatedRoot Elkies28.K28R055.datum163.translatedRoot
    Elkies28.K28R055.datum161.exponent Elkies28.K28R055.datum162.exponent Elkies28.K28R055.datum163.exponent
    Elkies28.K28R055.datum161.root Elkies28.K28R055.datum162.root Elkies28.K28R055.datum163.root
    11178 11179 11180
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum161 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum161 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum161 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11178, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum162 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum162 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum162 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11179, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum163 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum163 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum163 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11180, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135502) =
      [(11178, 2), (11179, 2), (11180, 2)])

/-- Fully split scalar CSR row 135503, above 118343. -/
theorem row_135503 : ordinaryPi (FullData.A.row (135503 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 118343) := ⟨Elkies28.K28R055.datum164.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135503 : Fin 149155) 118343
    Elkies28.K28R055.datum164.translatedRoot Elkies28.K28R055.datum165.translatedRoot Elkies28.K28R055.datum166.translatedRoot
    Elkies28.K28R055.datum164.exponent Elkies28.K28R055.datum165.exponent Elkies28.K28R055.datum166.exponent
    Elkies28.K28R055.datum164.root Elkies28.K28R055.datum165.root Elkies28.K28R055.datum166.root
    11181 11182 11183
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum164 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum164 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum164 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11181, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum165 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum165 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum165 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11182, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum166 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum166 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum166 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11183, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135503) =
      [(11181, 2), (11182, 2), (11183, 2)])

/-- Fully split scalar CSR row 135504, above 118361. -/
theorem row_135504 : ordinaryPi (FullData.A.row (135504 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 118361) := ⟨Elkies28.K28R055.datum167.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135504 : Fin 149155) 118361
    Elkies28.K28R055.datum167.translatedRoot Elkies28.K28R055.datum168.translatedRoot Elkies28.K28R055.datum169.translatedRoot
    Elkies28.K28R055.datum167.exponent Elkies28.K28R055.datum168.exponent Elkies28.K28R055.datum169.exponent
    Elkies28.K28R055.datum167.root Elkies28.K28R055.datum168.root Elkies28.K28R055.datum169.root
    11184 11185 11186
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum167 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum167 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum167 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11184, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum168 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum168 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum168 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11185, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum169 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum169 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum169 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11186, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135504) =
      [(11184, 2), (11185, 2), (11186, 2)])

/-- Fully split scalar CSR row 135505, above 118387. -/
theorem row_135505 : ordinaryPi (FullData.A.row (135505 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 118387) := ⟨Elkies28.K28R055.datum172.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135505 : Fin 149155) 118387
    Elkies28.K28R055.datum172.translatedRoot Elkies28.K28R055.datum173.translatedRoot Elkies28.K28R055.datum174.translatedRoot
    Elkies28.K28R055.datum172.exponent Elkies28.K28R055.datum173.exponent Elkies28.K28R055.datum174.exponent
    Elkies28.K28R055.datum172.root Elkies28.K28R055.datum173.root Elkies28.K28R055.datum174.root
    11189 11190 11191
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum172 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum172 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum172 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11189, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum173 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum173 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum173 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11190, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum174 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum174 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum174 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11191, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135505) =
      [(11189, 2), (11190, 2), (11191, 2)])

/-- Fully split scalar CSR row 135506, above 118453. -/
theorem row_135506 : ordinaryPi (FullData.A.row (135506 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 118453) := ⟨Elkies28.K28R055.datum180.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135506 : Fin 149155) 118453
    Elkies28.K28R055.datum180.translatedRoot Elkies28.K28R055.datum181.translatedRoot Elkies28.K28R055.datum182.translatedRoot
    Elkies28.K28R055.datum180.exponent Elkies28.K28R055.datum181.exponent Elkies28.K28R055.datum182.exponent
    Elkies28.K28R055.datum180.root Elkies28.K28R055.datum181.root Elkies28.K28R055.datum182.root
    11197 11198 11199
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum180 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum180 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum180 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11197, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum181 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum181 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum181 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11198, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum182 ∈ Elkies28.K28C055.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum182 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum182 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11199, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135506) =
      [(11197, 2), (11198, 2), (11199, 2)])

/-- Fully split scalar CSR row 135507, above 118549. -/
theorem row_135507 : ordinaryPi (FullData.A.row (135507 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 118549) := ⟨Elkies28.K28R055.datum188.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135507 : Fin 149155) 118549
    Elkies28.K28R055.datum188.translatedRoot Elkies28.K28R055.datum189.translatedRoot Elkies28.K28R055.datum190.translatedRoot
    Elkies28.K28R055.datum188.exponent Elkies28.K28R055.datum189.exponent Elkies28.K28R055.datum190.exponent
    Elkies28.K28R055.datum188.root Elkies28.K28R055.datum189.root Elkies28.K28R055.datum190.root
    11205 11206 11207
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum188 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum188 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum188 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11205, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum189 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum189 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum189 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11206, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum190 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum190 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum190 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11207, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135507) =
      [(11205, 2), (11206, 2), (11207, 2)])

/-- Fully split scalar CSR row 135508, above 118751. -/
theorem row_135508 : ordinaryPi (FullData.A.row (135508 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 118751) := ⟨Elkies28.K28R056.datum002.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135508 : Fin 149155) 118751
    Elkies28.K28R056.datum002.translatedRoot Elkies28.K28R056.datum003.translatedRoot Elkies28.K28R056.datum004.translatedRoot
    Elkies28.K28R056.datum002.exponent Elkies28.K28R056.datum003.exponent Elkies28.K28R056.datum004.exponent
    Elkies28.K28R056.datum002.root Elkies28.K28R056.datum003.root Elkies28.K28R056.datum004.root
    11219 11220 11221
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum002 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum002 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum002 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11219, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum003 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum003 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum003 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11220, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum004 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum004 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum004 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11221, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135508) =
      [(11219, 2), (11220, 2), (11221, 2)])

/-- Fully split scalar CSR row 135509, above 118801. -/
theorem row_135509 : ordinaryPi (FullData.A.row (135509 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 118801) := ⟨Elkies28.K28R056.datum008.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135509 : Fin 149155) 118801
    Elkies28.K28R056.datum008.translatedRoot Elkies28.K28R056.datum009.translatedRoot Elkies28.K28R056.datum010.translatedRoot
    Elkies28.K28R056.datum008.exponent Elkies28.K28R056.datum009.exponent Elkies28.K28R056.datum010.exponent
    Elkies28.K28R056.datum008.root Elkies28.K28R056.datum009.root Elkies28.K28R056.datum010.root
    11225 11226 11227
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum008 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum008 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum008 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11225, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum009 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum009 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum009 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11226, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum010 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum010 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum010 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11227, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135509) =
      [(11225, 2), (11226, 2), (11227, 2)])

/-- Fully split scalar CSR row 135510, above 118831. -/
theorem row_135510 : ordinaryPi (FullData.A.row (135510 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 118831) := ⟨Elkies28.K28R056.datum011.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135510 : Fin 149155) 118831
    Elkies28.K28R056.datum011.translatedRoot Elkies28.K28R056.datum012.translatedRoot Elkies28.K28R056.datum013.translatedRoot
    Elkies28.K28R056.datum011.exponent Elkies28.K28R056.datum012.exponent Elkies28.K28R056.datum013.exponent
    Elkies28.K28R056.datum011.root Elkies28.K28R056.datum012.root Elkies28.K28R056.datum013.root
    11228 11229 11230
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum011 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum011 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum011 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11228, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum012 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum012 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum012 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11229, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum013 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum013 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum013 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11230, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135510) =
      [(11228, 2), (11229, 2), (11230, 2)])

/-- Fully split scalar CSR row 135511, above 119047. -/
theorem row_135511 : ordinaryPi (FullData.A.row (135511 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 119047) := ⟨Elkies28.K28R056.datum028.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135511 : Fin 149155) 119047
    Elkies28.K28R056.datum028.translatedRoot Elkies28.K28R056.datum029.translatedRoot Elkies28.K28R056.datum030.translatedRoot
    Elkies28.K28R056.datum028.exponent Elkies28.K28R056.datum029.exponent Elkies28.K28R056.datum030.exponent
    Elkies28.K28R056.datum028.root Elkies28.K28R056.datum029.root Elkies28.K28R056.datum030.root
    11245 11246 11247
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum028 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum028 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum028 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11245, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum029 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum029 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum029 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11246, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum030 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum030 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum030 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11247, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135511) =
      [(11245, 2), (11246, 2), (11247, 2)])

/-- Fully split scalar CSR row 135512, above 119129. -/
theorem row_135512 : ordinaryPi (FullData.A.row (135512 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 119129) := ⟨Elkies28.K28R056.datum037.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135512 : Fin 149155) 119129
    Elkies28.K28R056.datum037.translatedRoot Elkies28.K28R056.datum038.translatedRoot Elkies28.K28R056.datum039.translatedRoot
    Elkies28.K28R056.datum037.exponent Elkies28.K28R056.datum038.exponent Elkies28.K28R056.datum039.exponent
    Elkies28.K28R056.datum037.root Elkies28.K28R056.datum038.root Elkies28.K28R056.datum039.root
    11254 11255 11256
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum037 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum037 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum037 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11254, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum038 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum038 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum038 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11255, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum039 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum039 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum039 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11256, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135512) =
      [(11254, 2), (11255, 2), (11256, 2)])

/-- Fully split scalar CSR row 135513, above 119183. -/
theorem row_135513 : ordinaryPi (FullData.A.row (135513 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 119183) := ⟨Elkies28.K28R056.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135513 : Fin 149155) 119183
    Elkies28.K28R056.datum041.translatedRoot Elkies28.K28R056.datum042.translatedRoot Elkies28.K28R056.datum043.translatedRoot
    Elkies28.K28R056.datum041.exponent Elkies28.K28R056.datum042.exponent Elkies28.K28R056.datum043.exponent
    Elkies28.K28R056.datum041.root Elkies28.K28R056.datum042.root Elkies28.K28R056.datum043.root
    11258 11259 11260
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum041 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum041 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum041 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11258, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum042 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum042 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum042 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11259, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum043 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum043 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum043 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11260, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135513) =
      [(11258, 2), (11259, 2), (11260, 2)])

/-- Fully split scalar CSR row 135514, above 119227. -/
theorem row_135514 : ordinaryPi (FullData.A.row (135514 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 119227) := ⟨Elkies28.K28R056.datum045.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135514 : Fin 149155) 119227
    Elkies28.K28R056.datum045.translatedRoot Elkies28.K28R056.datum046.translatedRoot Elkies28.K28R056.datum047.translatedRoot
    Elkies28.K28R056.datum045.exponent Elkies28.K28R056.datum046.exponent Elkies28.K28R056.datum047.exponent
    Elkies28.K28R056.datum045.root Elkies28.K28R056.datum046.root Elkies28.K28R056.datum047.root
    11262 11263 11264
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum045 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum045 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum045 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11262, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum046 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum046 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum046 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11263, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum047 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum047 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum047 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11264, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135514) =
      [(11262, 2), (11263, 2), (11264, 2)])

/-- Fully split scalar CSR row 135515, above 119311. -/
theorem row_135515 : ordinaryPi (FullData.A.row (135515 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 119311) := ⟨Elkies28.K28R056.datum051.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135515 : Fin 149155) 119311
    Elkies28.K28R056.datum051.translatedRoot Elkies28.K28R056.datum052.translatedRoot Elkies28.K28R056.datum053.translatedRoot
    Elkies28.K28R056.datum051.exponent Elkies28.K28R056.datum052.exponent Elkies28.K28R056.datum053.exponent
    Elkies28.K28R056.datum051.root Elkies28.K28R056.datum052.root Elkies28.K28R056.datum053.root
    11268 11269 11270
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum051 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum051 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum051 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11268, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum052 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum052 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum052 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11269, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum053 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum053 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum053 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11270, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135515) =
      [(11268, 2), (11269, 2), (11270, 2)])

/-- Fully split scalar CSR row 135516, above 119447. -/
theorem row_135516 : ordinaryPi (FullData.A.row (135516 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 119447) := ⟨Elkies28.K28R056.datum057.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135516 : Fin 149155) 119447
    Elkies28.K28R056.datum057.translatedRoot Elkies28.K28R056.datum058.translatedRoot Elkies28.K28R056.datum059.translatedRoot
    Elkies28.K28R056.datum057.exponent Elkies28.K28R056.datum058.exponent Elkies28.K28R056.datum059.exponent
    Elkies28.K28R056.datum057.root Elkies28.K28R056.datum058.root Elkies28.K28R056.datum059.root
    11274 11275 11276
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum057 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum057 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum057 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11274, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum058 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum058 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum058 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11275, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum059 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum059 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum059 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11276, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135516) =
      [(11274, 2), (11275, 2), (11276, 2)])

/-- Fully split scalar CSR row 135517, above 119513. -/
theorem row_135517 : ordinaryPi (FullData.A.row (135517 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 119513) := ⟨Elkies28.K28R056.datum060.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135517 : Fin 149155) 119513
    Elkies28.K28R056.datum060.translatedRoot Elkies28.K28R056.datum061.translatedRoot Elkies28.K28R056.datum062.translatedRoot
    Elkies28.K28R056.datum060.exponent Elkies28.K28R056.datum061.exponent Elkies28.K28R056.datum062.exponent
    Elkies28.K28R056.datum060.root Elkies28.K28R056.datum061.root Elkies28.K28R056.datum062.root
    11277 11278 11279
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum060 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum060 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum060 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11277, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum061 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum061 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum061 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11278, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum062 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum062 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum062 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11279, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135517) =
      [(11277, 2), (11278, 2), (11279, 2)])

/-- Fully split scalar CSR row 135518, above 119569. -/
theorem row_135518 : ordinaryPi (FullData.A.row (135518 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 119569) := ⟨Elkies28.K28R056.datum066.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135518 : Fin 149155) 119569
    Elkies28.K28R056.datum066.translatedRoot Elkies28.K28R056.datum067.translatedRoot Elkies28.K28R056.datum068.translatedRoot
    Elkies28.K28R056.datum066.exponent Elkies28.K28R056.datum067.exponent Elkies28.K28R056.datum068.exponent
    Elkies28.K28R056.datum066.root Elkies28.K28R056.datum067.root Elkies28.K28R056.datum068.root
    11283 11284 11285
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum066 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum066 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum066 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11283, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum067 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum067 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum067 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11284, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum068 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum068 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum068 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11285, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135518) =
      [(11283, 2), (11284, 2), (11285, 2)])

/-- Fully split scalar CSR row 135519, above 119591. -/
theorem row_135519 : ordinaryPi (FullData.A.row (135519 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 119591) := ⟨Elkies28.K28R056.datum069.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135519 : Fin 149155) 119591
    Elkies28.K28R056.datum069.translatedRoot Elkies28.K28R056.datum070.translatedRoot Elkies28.K28R056.datum071.translatedRoot
    Elkies28.K28R056.datum069.exponent Elkies28.K28R056.datum070.exponent Elkies28.K28R056.datum071.exponent
    Elkies28.K28R056.datum069.root Elkies28.K28R056.datum070.root Elkies28.K28R056.datum071.root
    11286 11287 11288
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum069 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum069 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum069 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11286, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum070 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum070 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum070 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11287, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum071 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum071 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum071 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11288, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135519) =
      [(11286, 2), (11287, 2), (11288, 2)])

/-- Fully split scalar CSR row 135520, above 119659. -/
theorem row_135520 : ordinaryPi (FullData.A.row (135520 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 119659) := ⟨Elkies28.K28R056.datum073.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135520 : Fin 149155) 119659
    Elkies28.K28R056.datum073.translatedRoot Elkies28.K28R056.datum074.translatedRoot Elkies28.K28R056.datum075.translatedRoot
    Elkies28.K28R056.datum073.exponent Elkies28.K28R056.datum074.exponent Elkies28.K28R056.datum075.exponent
    Elkies28.K28R056.datum073.root Elkies28.K28R056.datum074.root Elkies28.K28R056.datum075.root
    11290 11291 11292
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum073 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum073 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum073 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11290, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum074 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum074 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum074 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11291, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum075 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum075 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum075 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11292, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135520) =
      [(11290, 2), (11291, 2), (11292, 2)])

/-- Fully split scalar CSR row 135521, above 119723. -/
theorem row_135521 : ordinaryPi (FullData.A.row (135521 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 119723) := ⟨Elkies28.K28R056.datum081.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135521 : Fin 149155) 119723
    Elkies28.K28R056.datum081.translatedRoot Elkies28.K28R056.datum082.translatedRoot Elkies28.K28R056.datum083.translatedRoot
    Elkies28.K28R056.datum081.exponent Elkies28.K28R056.datum082.exponent Elkies28.K28R056.datum083.exponent
    Elkies28.K28R056.datum081.root Elkies28.K28R056.datum082.root Elkies28.K28R056.datum083.root
    11298 11299 11300
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum081 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum081 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum081 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11298, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum082 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum082 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum082 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11299, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum083 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum083 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum083 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11300, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135521) =
      [(11298, 2), (11299, 2), (11300, 2)])

/-- Fully split scalar CSR row 135522, above 119737. -/
theorem row_135522 : ordinaryPi (FullData.A.row (135522 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 119737) := ⟨Elkies28.K28R056.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135522 : Fin 149155) 119737
    Elkies28.K28R056.datum084.translatedRoot Elkies28.K28R056.datum085.translatedRoot Elkies28.K28R056.datum086.translatedRoot
    Elkies28.K28R056.datum084.exponent Elkies28.K28R056.datum085.exponent Elkies28.K28R056.datum086.exponent
    Elkies28.K28R056.datum084.root Elkies28.K28R056.datum085.root Elkies28.K28R056.datum086.root
    11301 11302 11303
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum084 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum084 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum084 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11301, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum085 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum085 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum085 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11302, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum086 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum086 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum086 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11303, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135522) =
      [(11301, 2), (11302, 2), (11303, 2)])

/-- Fully split scalar CSR row 135523, above 119839. -/
theorem row_135523 : ordinaryPi (FullData.A.row (135523 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 119839) := ⟨Elkies28.K28R056.datum092.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135523 : Fin 149155) 119839
    Elkies28.K28R056.datum092.translatedRoot Elkies28.K28R056.datum093.translatedRoot Elkies28.K28R056.datum094.translatedRoot
    Elkies28.K28R056.datum092.exponent Elkies28.K28R056.datum093.exponent Elkies28.K28R056.datum094.exponent
    Elkies28.K28R056.datum092.root Elkies28.K28R056.datum093.root Elkies28.K28R056.datum094.root
    11309 11310 11311
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum092 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum092 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum092 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11309, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum093 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum093 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum093 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11310, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum094 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum094 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum094 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11311, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135523) =
      [(11309, 2), (11310, 2), (11311, 2)])

/-- Fully split scalar CSR row 135524, above 119849. -/
theorem row_135524 : ordinaryPi (FullData.A.row (135524 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 119849) := ⟨Elkies28.K28R056.datum095.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135524 : Fin 149155) 119849
    Elkies28.K28R056.datum095.translatedRoot Elkies28.K28R056.datum096.translatedRoot Elkies28.K28R056.datum097.translatedRoot
    Elkies28.K28R056.datum095.exponent Elkies28.K28R056.datum096.exponent Elkies28.K28R056.datum097.exponent
    Elkies28.K28R056.datum095.root Elkies28.K28R056.datum096.root Elkies28.K28R056.datum097.root
    11312 11313 11314
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum095 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum095 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum095 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11312, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum096 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum096 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum096 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11313, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum097 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum097 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum097 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11314, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135524) =
      [(11312, 2), (11313, 2), (11314, 2)])

/-- Fully split scalar CSR row 135525, above 119923. -/
theorem row_135525 : ordinaryPi (FullData.A.row (135525 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 119923) := ⟨Elkies28.K28R056.datum101.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135525 : Fin 149155) 119923
    Elkies28.K28R056.datum101.translatedRoot Elkies28.K28R056.datum102.translatedRoot Elkies28.K28R056.datum103.translatedRoot
    Elkies28.K28R056.datum101.exponent Elkies28.K28R056.datum102.exponent Elkies28.K28R056.datum103.exponent
    Elkies28.K28R056.datum101.root Elkies28.K28R056.datum102.root Elkies28.K28R056.datum103.root
    11318 11319 11320
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum101 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum101 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum101 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11318, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum102 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum102 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum102 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11319, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum103 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum103 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum103 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11320, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135525) =
      [(11318, 2), (11319, 2), (11320, 2)])

/-- Fully split scalar CSR row 135526, above 119929. -/
theorem row_135526 : ordinaryPi (FullData.A.row (135526 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 119929) := ⟨Elkies28.K28R056.datum104.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135526 : Fin 149155) 119929
    Elkies28.K28R056.datum104.translatedRoot Elkies28.K28R056.datum105.translatedRoot Elkies28.K28R056.datum106.translatedRoot
    Elkies28.K28R056.datum104.exponent Elkies28.K28R056.datum105.exponent Elkies28.K28R056.datum106.exponent
    Elkies28.K28R056.datum104.root Elkies28.K28R056.datum105.root Elkies28.K28R056.datum106.root
    11321 11322 11323
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum104 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum104 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum104 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum105 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum105 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum105 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11322, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum106 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum106 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum106 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11323, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135526) =
      [(11321, 2), (11322, 2), (11323, 2)])

/-- Fully split scalar CSR row 135527, above 119953. -/
theorem row_135527 : ordinaryPi (FullData.A.row (135527 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 119953) := ⟨Elkies28.K28R056.datum107.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135527 : Fin 149155) 119953
    Elkies28.K28R056.datum107.translatedRoot Elkies28.K28R056.datum108.translatedRoot Elkies28.K28R056.datum109.translatedRoot
    Elkies28.K28R056.datum107.exponent Elkies28.K28R056.datum108.exponent Elkies28.K28R056.datum109.exponent
    Elkies28.K28R056.datum107.root Elkies28.K28R056.datum108.root Elkies28.K28R056.datum109.root
    11324 11325 11326
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum107 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum107 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum107 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11324, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum108 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum108 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum108 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11325, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum109 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum109 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum109 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11326, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135527) =
      [(11324, 2), (11325, 2), (11326, 2)])

/-- Fully split scalar CSR row 135528, above 119981. -/
theorem row_135528 : ordinaryPi (FullData.A.row (135528 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 119981) := ⟨Elkies28.K28R056.datum112.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135528 : Fin 149155) 119981
    Elkies28.K28R056.datum112.translatedRoot Elkies28.K28R056.datum113.translatedRoot Elkies28.K28R056.datum114.translatedRoot
    Elkies28.K28R056.datum112.exponent Elkies28.K28R056.datum113.exponent Elkies28.K28R056.datum114.exponent
    Elkies28.K28R056.datum112.root Elkies28.K28R056.datum113.root Elkies28.K28R056.datum114.root
    11329 11330 11331
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum112 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum112 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum112 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11329, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum113 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum113 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum113 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11330, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum114 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum114 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum114 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11331, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135528) =
      [(11329, 2), (11330, 2), (11331, 2)])

/-- Fully split scalar CSR row 135529, above 119983. -/
theorem row_135529 : ordinaryPi (FullData.A.row (135529 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 119983) := ⟨Elkies28.K28R056.datum115.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135529 : Fin 149155) 119983
    Elkies28.K28R056.datum115.translatedRoot Elkies28.K28R056.datum116.translatedRoot Elkies28.K28R056.datum117.translatedRoot
    Elkies28.K28R056.datum115.exponent Elkies28.K28R056.datum116.exponent Elkies28.K28R056.datum117.exponent
    Elkies28.K28R056.datum115.root Elkies28.K28R056.datum116.root Elkies28.K28R056.datum117.root
    11332 11333 11334
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum115 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum115 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum115 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11332, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum116 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum116 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum116 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11333, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum117 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum117 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum117 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11334, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135529) =
      [(11332, 2), (11333, 2), (11334, 2)])

/-- Fully split scalar CSR row 135530, above 120163. -/
theorem row_135530 : ordinaryPi (FullData.A.row (135530 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 120163) := ⟨Elkies28.K28R056.datum128.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135530 : Fin 149155) 120163
    Elkies28.K28R056.datum128.translatedRoot Elkies28.K28R056.datum129.translatedRoot Elkies28.K28R056.datum130.translatedRoot
    Elkies28.K28R056.datum128.exponent Elkies28.K28R056.datum129.exponent Elkies28.K28R056.datum130.exponent
    Elkies28.K28R056.datum128.root Elkies28.K28R056.datum129.root Elkies28.K28R056.datum130.root
    11345 11346 11347
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum128 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum128 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum128 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11345, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum129 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum129 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum129 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11346, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum130 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum130 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum130 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11347, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135530) =
      [(11345, 2), (11346, 2), (11347, 2)])

/-- Fully split scalar CSR row 135531, above 120209. -/
theorem row_135531 : ordinaryPi (FullData.A.row (135531 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 120209) := ⟨Elkies28.K28R056.datum133.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135531 : Fin 149155) 120209
    Elkies28.K28R056.datum133.translatedRoot Elkies28.K28R056.datum134.translatedRoot Elkies28.K28R056.datum135.translatedRoot
    Elkies28.K28R056.datum133.exponent Elkies28.K28R056.datum134.exponent Elkies28.K28R056.datum135.exponent
    Elkies28.K28R056.datum133.root Elkies28.K28R056.datum134.root Elkies28.K28R056.datum135.root
    11350 11351 11352
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum133 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum133 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum133 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11350, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum134 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum134 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum134 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11351, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum135 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum135 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum135 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11352, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135531) =
      [(11350, 2), (11351, 2), (11352, 2)])

/-- Fully split scalar CSR row 135532, above 120431. -/
theorem row_135532 : ordinaryPi (FullData.A.row (135532 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 120431) := ⟨Elkies28.K28R056.datum145.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135532 : Fin 149155) 120431
    Elkies28.K28R056.datum145.translatedRoot Elkies28.K28R056.datum146.translatedRoot Elkies28.K28R056.datum147.translatedRoot
    Elkies28.K28R056.datum145.exponent Elkies28.K28R056.datum146.exponent Elkies28.K28R056.datum147.exponent
    Elkies28.K28R056.datum145.root Elkies28.K28R056.datum146.root Elkies28.K28R056.datum147.root
    11362 11363 11364
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum145 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum145 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum145 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11362, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum146 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum146 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum146 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11363, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum147 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum147 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum147 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11364, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135532) =
      [(11362, 2), (11363, 2), (11364, 2)])

/-- Fully split scalar CSR row 135533, above 120551. -/
theorem row_135533 : ordinaryPi (FullData.A.row (135533 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 120551) := ⟨Elkies28.K28R056.datum151.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135533 : Fin 149155) 120551
    Elkies28.K28R056.datum151.translatedRoot Elkies28.K28R056.datum152.translatedRoot Elkies28.K28R056.datum153.translatedRoot
    Elkies28.K28R056.datum151.exponent Elkies28.K28R056.datum152.exponent Elkies28.K28R056.datum153.exponent
    Elkies28.K28R056.datum151.root Elkies28.K28R056.datum152.root Elkies28.K28R056.datum153.root
    11368 11369 11370
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum151 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum151 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum151 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11368, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum152 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum152 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum152 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11369, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum153 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum153 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum153 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11370, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135533) =
      [(11368, 2), (11369, 2), (11370, 2)])

/-- Fully split scalar CSR row 135534, above 120677. -/
theorem row_135534 : ordinaryPi (FullData.A.row (135534 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 120677) := ⟨Elkies28.K28R056.datum162.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135534 : Fin 149155) 120677
    Elkies28.K28R056.datum162.translatedRoot Elkies28.K28R056.datum163.translatedRoot Elkies28.K28R056.datum164.translatedRoot
    Elkies28.K28R056.datum162.exponent Elkies28.K28R056.datum163.exponent Elkies28.K28R056.datum164.exponent
    Elkies28.K28R056.datum162.root Elkies28.K28R056.datum163.root Elkies28.K28R056.datum164.root
    11379 11380 11381
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum162 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum162 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum162 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11379, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum163 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum163 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum163 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11380, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum164 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum164 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum164 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11381, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135534) =
      [(11379, 2), (11380, 2), (11381, 2)])

/-- Fully split scalar CSR row 135535, above 120691. -/
theorem row_135535 : ordinaryPi (FullData.A.row (135535 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 120691) := ⟨Elkies28.K28R056.datum165.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135535 : Fin 149155) 120691
    Elkies28.K28R056.datum165.translatedRoot Elkies28.K28R056.datum166.translatedRoot Elkies28.K28R056.datum167.translatedRoot
    Elkies28.K28R056.datum165.exponent Elkies28.K28R056.datum166.exponent Elkies28.K28R056.datum167.exponent
    Elkies28.K28R056.datum165.root Elkies28.K28R056.datum166.root Elkies28.K28R056.datum167.root
    11382 11383 11384
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum165 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum165 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum165 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11382, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum166 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum166 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum166 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11383, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum167 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum167 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum167 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11384, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135535) =
      [(11382, 2), (11383, 2), (11384, 2)])

/-- Fully split scalar CSR row 135536, above 120823. -/
theorem row_135536 : ordinaryPi (FullData.A.row (135536 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 120823) := ⟨Elkies28.K28R056.datum174.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135536 : Fin 149155) 120823
    Elkies28.K28R056.datum174.translatedRoot Elkies28.K28R056.datum175.translatedRoot Elkies28.K28R056.datum176.translatedRoot
    Elkies28.K28R056.datum174.exponent Elkies28.K28R056.datum175.exponent Elkies28.K28R056.datum176.exponent
    Elkies28.K28R056.datum174.root Elkies28.K28R056.datum175.root Elkies28.K28R056.datum176.root
    11391 11392 11393
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum174 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum174 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum174 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11391, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum175 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum175 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum175 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11392, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum176 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum176 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum176 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11393, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135536) =
      [(11391, 2), (11392, 2), (11393, 2)])

/-- Fully split scalar CSR row 135537, above 120899. -/
theorem row_135537 : ordinaryPi (FullData.A.row (135537 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 120899) := ⟨Elkies28.K28R056.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135537 : Fin 149155) 120899
    Elkies28.K28R056.datum181.translatedRoot Elkies28.K28R056.datum182.translatedRoot Elkies28.K28R056.datum183.translatedRoot
    Elkies28.K28R056.datum181.exponent Elkies28.K28R056.datum182.exponent Elkies28.K28R056.datum183.exponent
    Elkies28.K28R056.datum181.root Elkies28.K28R056.datum182.root Elkies28.K28R056.datum183.root
    11398 11399 11400
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum181 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum181 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum181 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11398, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum182 ∈ Elkies28.K28C056.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum182 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum182 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11399, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum183 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum183 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum183 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11400, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135537) =
      [(11398, 2), (11399, 2), (11400, 2)])

/-- Fully split scalar CSR row 135538, above 120919. -/
theorem row_135538 : ordinaryPi (FullData.A.row (135538 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 120919) := ⟨Elkies28.K28R056.datum186.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135538 : Fin 149155) 120919
    Elkies28.K28R056.datum186.translatedRoot Elkies28.K28R056.datum187.translatedRoot Elkies28.K28R056.datum188.translatedRoot
    Elkies28.K28R056.datum186.exponent Elkies28.K28R056.datum187.exponent Elkies28.K28R056.datum188.exponent
    Elkies28.K28R056.datum186.root Elkies28.K28R056.datum187.root Elkies28.K28R056.datum188.root
    11403 11404 11405
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum186 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum186 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum186 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11403, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum187 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum187 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum187 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11404, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum188 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum188 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum188 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11405, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135538) =
      [(11403, 2), (11404, 2), (11405, 2)])

/-- Fully split scalar CSR row 135539, above 121007. -/
theorem row_135539 : ordinaryPi (FullData.A.row (135539 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 121007) := ⟨Elkies28.K28R056.datum194.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135539 : Fin 149155) 121007
    Elkies28.K28R056.datum194.translatedRoot Elkies28.K28R056.datum195.translatedRoot Elkies28.K28R056.datum196.translatedRoot
    Elkies28.K28R056.datum194.exponent Elkies28.K28R056.datum195.exponent Elkies28.K28R056.datum196.exponent
    Elkies28.K28R056.datum194.root Elkies28.K28R056.datum195.root Elkies28.K28R056.datum196.root
    11411 11412 11413
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum194 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum194 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum194 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11411, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum195 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum195 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum195 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11412, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum196 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum196 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum196 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11413, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135539) =
      [(11411, 2), (11412, 2), (11413, 2)])

/-- Fully split scalar CSR row 135540, above 121081. -/
theorem row_135540 : ordinaryPi (FullData.A.row (135540 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 121081) := ⟨Elkies28.K28R057.datum001.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135540 : Fin 149155) 121081
    Elkies28.K28R057.datum001.translatedRoot Elkies28.K28R057.datum002.translatedRoot Elkies28.K28R057.datum003.translatedRoot
    Elkies28.K28R057.datum001.exponent Elkies28.K28R057.datum002.exponent Elkies28.K28R057.datum003.exponent
    Elkies28.K28R057.datum001.root Elkies28.K28R057.datum002.root Elkies28.K28R057.datum003.root
    11418 11419 11420
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum001 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum001 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum001 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11418, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum002 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum002 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum002 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11419, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum003 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum003 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum003 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11420, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135540) =
      [(11418, 2), (11419, 2), (11420, 2)])

/-- Fully split scalar CSR row 135541, above 121123. -/
theorem row_135541 : ordinaryPi (FullData.A.row (135541 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 121123) := ⟨Elkies28.K28R057.datum004.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135541 : Fin 149155) 121123
    Elkies28.K28R057.datum004.translatedRoot Elkies28.K28R057.datum005.translatedRoot Elkies28.K28R057.datum006.translatedRoot
    Elkies28.K28R057.datum004.exponent Elkies28.K28R057.datum005.exponent Elkies28.K28R057.datum006.exponent
    Elkies28.K28R057.datum004.root Elkies28.K28R057.datum005.root Elkies28.K28R057.datum006.root
    11421 11422 11423
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum004 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum004 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum004 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11421, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum005 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum005 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum005 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11422, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum006 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum006 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum006 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11423, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135541) =
      [(11421, 2), (11422, 2), (11423, 2)])

/-- Fully split scalar CSR row 135542, above 121181. -/
theorem row_135542 : ordinaryPi (FullData.A.row (135542 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 121181) := ⟨Elkies28.K28R057.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135542 : Fin 149155) 121181
    Elkies28.K28R057.datum009.translatedRoot Elkies28.K28R057.datum010.translatedRoot Elkies28.K28R057.datum011.translatedRoot
    Elkies28.K28R057.datum009.exponent Elkies28.K28R057.datum010.exponent Elkies28.K28R057.datum011.exponent
    Elkies28.K28R057.datum009.root Elkies28.K28R057.datum010.root Elkies28.K28R057.datum011.root
    11426 11427 11428
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum009 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum009 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum009 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11426, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum010 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum010 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum010 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11427, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum011 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum011 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum011 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11428, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135542) =
      [(11426, 2), (11427, 2), (11428, 2)])

/-- Fully split scalar CSR row 135543, above 121343. -/
theorem row_135543 : ordinaryPi (FullData.A.row (135543 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 121343) := ⟨Elkies28.K28R057.datum019.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135543 : Fin 149155) 121343
    Elkies28.K28R057.datum019.translatedRoot Elkies28.K28R057.datum020.translatedRoot Elkies28.K28R057.datum021.translatedRoot
    Elkies28.K28R057.datum019.exponent Elkies28.K28R057.datum020.exponent Elkies28.K28R057.datum021.exponent
    Elkies28.K28R057.datum019.root Elkies28.K28R057.datum020.root Elkies28.K28R057.datum021.root
    11436 11437 11438
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum019 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum019 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum019 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11436, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum020 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum020 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum020 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11437, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum021 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum021 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum021 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11438, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135543) =
      [(11436, 2), (11437, 2), (11438, 2)])

/-- Fully split scalar CSR row 135544, above 121579. -/
theorem row_135544 : ordinaryPi (FullData.A.row (135544 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 121579) := ⟨Elkies28.K28R057.datum039.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135544 : Fin 149155) 121579
    Elkies28.K28R057.datum039.translatedRoot Elkies28.K28R057.datum040.translatedRoot Elkies28.K28R057.datum041.translatedRoot
    Elkies28.K28R057.datum039.exponent Elkies28.K28R057.datum040.exponent Elkies28.K28R057.datum041.exponent
    Elkies28.K28R057.datum039.root Elkies28.K28R057.datum040.root Elkies28.K28R057.datum041.root
    11456 11457 11458
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum039 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum039 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum039 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11456, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum040 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum040 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum040 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11457, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum041 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum041 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum041 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11458, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135544) =
      [(11456, 2), (11457, 2), (11458, 2)])

/-- Fully split scalar CSR row 135545, above 121591. -/
theorem row_135545 : ordinaryPi (FullData.A.row (135545 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 121591) := ⟨Elkies28.K28R057.datum042.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135545 : Fin 149155) 121591
    Elkies28.K28R057.datum042.translatedRoot Elkies28.K28R057.datum043.translatedRoot Elkies28.K28R057.datum044.translatedRoot
    Elkies28.K28R057.datum042.exponent Elkies28.K28R057.datum043.exponent Elkies28.K28R057.datum044.exponent
    Elkies28.K28R057.datum042.root Elkies28.K28R057.datum043.root Elkies28.K28R057.datum044.root
    11459 11460 11461
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum042 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum042 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum042 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11459, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum043 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum043 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum043 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11460, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum044 ∈ Elkies28.K28C057.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum044 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum044 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R057.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨11461, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135545) =
      [(11459, 2), (11460, 2), (11461, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
